#!/usr/bin/env python3
"""Rebuild and check the Somu–Tran density results. Requires the pinned built Formal Conjectures checkout."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
PIN = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
AXIOM_REPORT = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
TARGETS = ("DensityHarmonic", "DensitySourceStatement", "DensityQuantitativeStatement", "DensityRationalStatement",
           "DensityFractionExamples", "DensitySquareEffective")
REQUIRED = {
    "SomuTran.Density.SourceStatement.representation_density_one_iff",
    "SomuTran.Density.SourceStatement.multiplicity_density_one",
    "SomuTran.Density.SourceStatement.exceptional_lower_density",
    "SomuTran.Density.SourceStatement.quantitative_multiplicity",
    "SomuTran.Density.SourceStatement.representationCount_eq",
    "SomuTran.Density.representations_of_reciprocals",
    "SomuTran.Density.SourceStatement.rational_density",
    "SomuTran.Density.SourceStatement.density_five_sixths_iff",
    "SomuTran.Density.square_density_interval",
    "SomuTran.Density.square_representation_density",
    "SomuTran.Density.SourceStatement.all_orders_density",
    "SomuTran.Density.multiplicity_density_twenty_four_twenty_eight",
}


def code_without_comments(source):
    """Strip Lean line comments and nested block comments for the tactic scan."""
    parts = []
    depth = index = 0
    while index < len(source):
        if depth == 0 and source.startswith("--", index):
            end = source.find("\n", index)
            index = len(source) if end < 0 else end
        elif source.startswith("/-", index):
            parts.append(" ")
            depth += 1
            index += 2
        elif depth and source.startswith("-/", index):
            depth -= 1
            index += 2
        else:
            if not depth:
                parts.append(source[index])
            index += 1
    return "".join(parts)


def run(args, **options):
    return subprocess.run(args, check=True, text=True, **options)


def locate_formal(explicit):
    if explicit:
        return explicit.resolve()
    if os.environ.get("FORMAL_CONJECTURES_DIR"):
        return Path(os.environ["FORMAL_CONJECTURES_DIR"]).resolve()
    for start in (HERE, Path.cwd()):
        for root in (start, *start.parents):
            for candidate in (root, root / ".tooling/formal-conjectures", root / ".oma/formal-conjectures", root / "formal-conjectures"):
                if (candidate / "FormalConjecturesForMathlib").is_dir():
                    return candidate
    raise SystemExit("Pass --formal-conjectures PATH to the built, pinned Formal Conjectures checkout.")


def locate_lean(formal, explicit):
    if explicit:
        return explicit.resolve()
    toolchain = (formal / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    homes = [formal.parent / "elan", Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))]
    for home in homes:
        candidate = home / "toolchains" / toolchain / "bin/lean"
        if candidate.is_file():
            return candidate
    candidate = shutil.which("lean")
    if not candidate:
        raise SystemExit("Pass --lean PATH to the pinned Lean executable or install it with elan.")
    return Path(candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formal-conjectures", type=Path)
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--practical-source", type=Path)
    parser.add_argument("--json", type=Path, help="Save the source hashes and checked axiom reports.")
    parser.add_argument("--export-oleans", type=Path, help="Export verified oleans to a new or empty directory.")
    args = parser.parse_args()
    export_dir = args.export_oleans.resolve() if args.export_oleans else None
    if export_dir and export_dir.exists() and (not export_dir.is_dir() or any(export_dir.iterdir())):
        raise SystemExit("--export-oleans requires a new or empty directory.")
    formal = locate_formal(args.formal_conjectures)
    revision = run(["git", "-C", formal, "rev-parse", "HEAD"], capture_output=True).stdout.strip()
    if revision != PIN:
        raise SystemExit(f"Formal Conjectures HEAD {revision} differs from the required pin {PIN}.")
    lean = locate_lean(formal, args.lean)
    version = run([lean, "--version"], cwd=formal, capture_output=True).stdout.strip()
    toolchain = (formal / "lean-toolchain").read_text().strip()
    if toolchain.rsplit(":v", 1)[1] not in version.split(",")[0]:
        raise SystemExit(f"Toolchain mismatch: wanted {toolchain}, found {version}.")
    practical = args.practical_source or HERE / "Practical.lean"
    if not practical.is_file() and not args.practical_source:
        practical = HERE.parent / "oeis-a373687/Practical.lean"
    if not practical.is_file():
        raise SystemExit("Pass --practical-source PATH to the companion Practical.lean source.")
    sources = {p.stem: p for p in HERE.glob("Density*.lean")}
    sources["Practical"] = practical
    dependencies = [formal / ".lake/build/lib/lean"]
    dependencies.extend(sorted((formal / ".lake/packages").glob("*/.lake/build/lib/lean")))
    if not any((p / "Mathlib.olean").is_file() for p in dependencies):
        raise SystemExit("Build or download the mathlib oleans in the pinned Formal Conjectures checkout first.")

    hashes = {}
    reports = {}
    with tempfile.TemporaryDirectory(prefix="somu-tran-density-") as tmp:
        stage = Path(tmp) / "sources"
        output = Path(tmp) / "oleans"
        stage.mkdir()
        output.mkdir()
        env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, [output, *dependencies]))}

        def compile_module(name):
            if name in hashes:
                return
            source = sources[name]
            data = source.read_bytes()
            body = data.decode()
            if re.search(r"\b(sorryAx|sorry|admit|native_decide|axiom)\b", code_without_comments(body)):
                raise SystemExit(f"Untrusted declaration or tactic in {source.name}.")
            for spec in re.findall(r"^import\s+([\w.]+)\s*$", body, re.MULTILINE):
                if spec in sources:
                    compile_module(spec)
                elif not any((path / (spec.replace(".", "/") + ".olean")).is_file() for path in dependencies):
                    raise SystemExit(f"Unresolved import {spec} in {source.name}.")
            dest = stage / f"{name}.lean"
            dest.write_bytes(data)
            print(f"Checking {dest.name}", flush=True)
            result = subprocess.run(
                [lean, "-j", "1", "-R", stage, "-o", output / f"{name}.olean", dest],
                cwd=formal, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.stdout:
                print(result.stdout, end="", flush=True)
            if result.returncode or re.search(r"\b(sorryAx|sorry|admit|native_decide)\b", result.stdout):
                raise SystemExit(f"Kernel check failed for {name}.")
            for theorem, raw in AXIOM_REPORT.findall(result.stdout):
                axioms = {a.strip() for a in raw.split(",") if a.strip()}
                if not axioms <= STANDARD_AXIOMS:
                    raise SystemExit(f"Unexpected axioms for {theorem}: {sorted(axioms)}.")
                reports[theorem] = sorted(axioms)
            hashes[name] = hashlib.sha256(data).hexdigest()

        for name in TARGETS:
            compile_module(name)

        if not REQUIRED <= reports.keys():
            raise SystemExit(f"Missing final axiom reports: {sorted(REQUIRED - reports.keys())}")
        if export_dir:
            export_dir.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.TemporaryDirectory(dir=export_dir.parent, prefix="density-export-") as tmp_export:
                ready = Path(tmp_export) / "oleans"
                shutil.copytree(output, ready)
                os.replace(ready, export_dir)
    report = {"formal_conjectures": revision, "lean": version, "modules_sha256": hashes,
              "theorems_and_axioms": reports}
    if args.json:
        args.json.write_text(json.dumps(report, indent=2) + "\n")
    print(f"Verified {len(hashes)} fresh local modules and {len(reports)} axiom reports.")


if __name__ == "__main__":
    main()
