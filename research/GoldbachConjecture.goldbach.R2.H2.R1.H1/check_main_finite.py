#!/usr/bin/env python3
"""Regenerate and kernel-check the short-divisor main term through one million."""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WEIGHTED = HERE.with_name("GoldbachConjecture.goldbach.R2.H2.R1.H2")
sys.path.insert(0, str(WEIGHTED))
from check_full_finite import FORMAL_PIN, CATALOGUE_PIN, REDUCTIONS, STANDARD, check_tools, compile_module


def stage(source_dir, repo, combine):
    reductions = source_dir / "OMAReductions"
    reductions.mkdir(parents=True)
    for suffix, digest in REDUCTIONS.items():
        if suffix not in ("R2", "R2.H2.R1"):
            continue
        name = "GoldbachConjecture.goldbach." + suffix
        rel = f"reductions/{name}.lean"
        original = repo / rel
        if original.is_file() and hashlib.sha256(original.read_bytes()).hexdigest() == digest:
            data = original.read_bytes()
        else:
            data = subprocess.check_output(["git", "-C", repo, "show", f"{CATALOGUE_PIN}:{rel}"])
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Source differs from the pinned {rel}.")
        (reductions / ("R_" + name.replace(".", "_") + ".lean")).write_bytes(data)
    for file in HERE.glob("*.lean"):
        shutil.copyfile(file, source_dir / file.name)
    shutil.copyfile(WEIGHTED / "FiniteLog.lean", source_dir / "FiniteLog.lean")
    subprocess.run([sys.executable, HERE / "generate_main_lanes.py", "--directory", source_dir], check=True)
    targets = {"MainTermProjectMillion"}
    if combine:
        targets.add("ShortDivisorsMillion")
    paths = {".".join(p.relative_to(source_dir).with_suffix("").parts): p for p in source_dir.rglob("*.lean")}
    dependencies = {}
    def visit(name):
        if name in dependencies:
            return
        imports = re.findall(r"^import\s+([\w.]+)", paths[name].read_text(), re.M)
        deps = {dep for dep in imports if dep in paths}
        for dep in imports:
            if dep not in paths and not dep.startswith(("Mathlib", "FormalConjectures")) and dep != "FullFinite":
                raise ValueError(f"Missing local source for the import {dep} from {name}.")
        dependencies[name] = deps
        for dep in deps:
            visit(dep)
    for target in targets:
        visit(target)
    return paths, dependencies


def build(args, directory):
    repo, formal, lean, version, libraries = check_tools(args)
    lib, logs, src = (directory / d for d in ("lib", "logs", "src"))
    for d in (lib, logs, src):
        d.mkdir()
    if args.include_short:
        weight_build = directory / "weighted"
        subprocess.run([sys.executable, WEIGHTED / "check_full_finite.py", "--repository", repo,
                        "--formal-conjectures", formal, "--lean", lean, "--jobs", str(args.jobs),
                        "--memory-mib", str(args.memory_mib), "--build-dir", weight_build], check=True)
        # Lean resolves a namespaced module in the first matching namespace directory.
        # The weighted library contains both public reductions and the proposed third one.
        search_paths = [weight_build / "lib", lib, *libraries]
    else:
        search_paths = [lib, *libraries]
    paths, dependencies = stage(src, repo, args.include_short)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search_paths)))
    waiting = set(dependencies)
    done = {}
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        active = {}
        while waiting or active:
            ready = sorted(name for name in waiting if dependencies[name] <= done.keys())
            for name in ready[:args.jobs-len(active)]:
                waiting.remove(name)
                task = pool.submit(compile_module, src, lib, logs, env, lean, paths, name, args.memory_mib)
                active[task] = name
            if not active:
                raise ValueError(f"Dependency cycle among {sorted(waiting)}")
            finished, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for future in finished:
                name = active.pop(future)
                done[name] = future.result()
                print(f'[{len(done)}/{len(dependencies)}] {name}, {done[name]["peak_private_mib"]} MiB', flush=True)
    required = {"MainTermMillion": {"OMA.GoldbachMainTerm.main_term_through_million"},
                "MainTermProjectMillion": {"OMA.GoldbachMainTerm.project_main_term_of_remaining"}}
    if args.include_short:
        required["ShortDivisorsMillion"] = {"OMA.GoldbachMainTerm.short_divisors_through_million",
                                             "OMA.GoldbachMainTerm.project_short_divisors_of_remaining"}
    for module, names in required.items():
        audit = done[module]["axioms"]
        if any(set(audit.get(name, [])) != STANDARD for name in names):
            raise RuntimeError(f"Missing or unexpected final axiom report for {module}: {audit}")
    return {"formal_conjectures_commit": FORMAL_PIN, "public_catalogue_commit": CATALOGUE_PIN,
            "lean": version, "first_even": 50002, "last_even": 1000000, "even_inputs": 475000, "modules": done}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    root = HERE.parent.parent
    default_repo = root if (root / "reductions").is_dir() else root / "open-math-agents"
    parser.add_argument("--repository", type=Path, default=os.getenv("OMA_REPO", default_repo))
    parser.add_argument("--formal-conjectures", type=Path, default=os.getenv("OMA_FC"))
    parser.add_argument("--lean", type=Path)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--memory-mib", type=int, default=1800)
    parser.add_argument("--build-dir", type=Path, help="Retain all sources, oleans and logs in this empty directory")
    parser.add_argument("--json", type=Path, help="Write the source digests and theorem axiom reports")
    parser.add_argument("--include-short", action="store_true",
                        help="Also regenerate the weighted H2 proof and check the combined short-divisor theorem")
    args = parser.parse_args()
    if args.formal_conjectures is None:
        candidates = [args.repository / ".oma/formal-conjectures", root / ".tooling/formal-conjectures"]
        args.formal_conjectures = next((p for p in candidates if (p / "lean-toolchain").exists()), candidates[0])
    if args.jobs <= 0 or args.memory_mib <= 0:
        parser.error("Job and memory limits must be positive.")
    if args.build_dir:
        args.build_dir.mkdir(parents=True, exist_ok=True)
        if any(args.build_dir.iterdir()):
            parser.error("--build-dir must be empty.")
        result = build(args, args.build_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="goldbach-main-term-") as name:
            result = build(args, Path(name))
    if args.json:
        args.json.write_text(json.dumps(result, sort_keys=True, indent=2) + "\n")
    print(result["modules"]["MainTermMillion"]["axioms"])


if __name__ == "__main__":
    main()
