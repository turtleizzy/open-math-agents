#!/usr/bin/env python3
"""Kernel-check the chosen signed Goldbach main-term results from local source."""
import argparse
import concurrent.futures as futures
from contextlib import contextmanager
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
WEIGHTED = HERE.with_name("GoldbachConjecture.goldbach.R2.H2.R1.H2")
sys.path.insert(0, str(WEIGHTED))
from check_full_finite import CATALOGUE_PIN, FORMAL_PIN, REDUCTIONS, STANDARD, check_tools, compile_module

BV_PIN = "7a1748306e026825ed6a5555516cc2f28989b2ac"
PNT_PIN = "0f15a38c619298b5cd786d39a84dd4bb8997324c"
MATHLIB_PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
def external_module(name):
    return name.startswith(("PrimeNumberTheoremAnd.", "BombieriVinogradov."))

IMPORT = re.compile(r"^import\s+([\w.]+)\s*$", re.M)
PRINT = re.compile(r"^#print axioms ([\w.]+)\s*$", re.M)
REDUCTION = {
    "OMAReductions.R_GoldbachConjecture_goldbach_R2": "R2",
    "OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1": "R2.H2.R1",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def head(project):
    return subprocess.check_output(["git", "-C", str(project), "rev-parse", "HEAD"], text=True).strip()


def local_source(name, repo):
    if name in REDUCTION:
        suffix = REDUCTION[name]
        relative = "reductions/GoldbachConjecture.goldbach." + suffix + ".lean"
        checkout = repo / relative
        if checkout.is_file() and digest(checkout) == REDUCTIONS[suffix]:
            return checkout.read_bytes()
        data = subprocess.check_output(["git", "-C", repo, "show", CATALOGUE_PIN + ":" + relative],
                                       env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
        if hashlib.sha256(data).hexdigest() != REDUCTIONS[suffix]:
            raise ValueError("Catalogue source hash mismatch for " + name)
        return data
    if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
        raise ValueError("Unsupported local module " + name)
    choices = [folder/(name+".lean") for folder in (HERE,WEIGHTED)]
    matches = [path for path in choices if path.is_file()]
    if len(matches) != 1:
        raise ValueError(f"Expected exactly one local source for {name}, found {matches}.")
    return matches[0].read_bytes()


def prepare(roots, src, repo):
    sources, dependencies, external = {}, {}, set()

    def visit(name):
        if name in sources:
            return
        data = local_source(name, repo)
        dest = src / (name.replace(".", "/") + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or data != dest.read_bytes():
            dest.write_bytes(data)
        sources[name] = dest
        deps = set(IMPORT.findall(data.decode()))
        external.update(dep for dep in deps if external_module(dep))
        dependencies[name] = {dep for dep in deps if not dep.startswith(("Mathlib", "FormalConjectures."))
                              and not external_module(dep)}
        for dep in sorted(dependencies[name]):
            visit(dep)

    for root in roots:
        visit(root)
    return sources, dependencies, external


def external_build(args, external, tools):
    repo, formal, lean, version, libraries = tools
    bv = args.bv_project.resolve()
    pnt = bv / ".lake/packages/PrimeNumberTheoremAnd"
    for checkout, pin in ((bv, BV_PIN), (pnt, PNT_PIN),
                          (bv/".lake/packages/mathlib", MATHLIB_PIN),
                          (formal/".lake/packages/mathlib", MATHLIB_PIN)):
        if head(checkout) != pin:
            raise ValueError("Wrong dependency revision at " + str(checkout))
    lake = lean.with_name("lake")
    env = dict(os.environ, PATH=str(lean.parent) + os.pathsep + os.environ["PATH"])
    subprocess.run([lake, "build", *["+"+mod+":olean" for mod in sorted(external)]],
                   cwd=bv, env=env, check=True)
    package = pnt/".lake/build/lib/lean"
    project_mod = "FormalConjectures.Wikipedia.GoldbachConjecture"
    official = formal/".lake/build/lib/lean"/(project_mod.replace(".", "/")+".olean")
    if not official.is_file():
        subprocess.run([lake, "build", "+" + project_mod + ":olean"], cwd=formal, env=env, check=True)
    pins = {"lean": version, "formal": FORMAL_PIN, "catalogue": CATALOGUE_PIN,
            "bv": BV_PIN, "pnt": PNT_PIN, "mathlib": MATHLIB_PIN}
    project_lib = bv/".lake/build/lib/lean"
    pins["external_oleans"] = {
        mod: digest((project_lib if mod.startswith("BombieriVinogradov.") else package) /
                    (mod.replace(".", "/")+".olean")) for mod in external}
    pins["external_oleans"][project_mod] = digest(official)
    # Prefer the formal project's Mathlib and permit only the pinned external package libraries.
    return lean, pins, [*libraries, project_lib, package, *sorted((bv/".lake/packages").glob("*/.lake/build/lib/lean"))]


def build(args, work):
    toolchain = check_tools(args)
    repo = toolchain[0]
    src, lib, logs = (work / p for p in ("src", "lib", "logs"))
    state = work / "passes.json"
    managed = work / ".main-term-checker"
    if not state.exists() and not managed.exists() and any(p.name != ".check.lock" for p in work.iterdir()):
        raise ValueError("A first build requires an empty directory.")
    managed.write_text("Staged sources for the Goldbach signed main-term checker.\n")
    for p in (src, lib, logs):
        p.mkdir(exist_ok=True)
    roots = args.root or ["MainTermAsymptotic"]
    paths, deps, external = prepare(roots, src, repo)
    lean, pins, libraries = external_build(args, external, toolchain)
    prior = json.loads(state.read_text()) if state.exists() else {"pins": pins, "modules": {}}
    checked_pins = prior["pins"]
    if any(checked_pins.get(k) != v for k,v in pins.items() if k != "external_oleans"):
        raise ValueError("The pinned toolchain changed; use an empty build directory.")
    old_external = checked_pins["external_oleans"]
    if any(name in old_external and old_external[name] != value for name,value in pins["external_oleans"].items()):
        raise ValueError("A pinned external binary changed; use an empty build directory.")
    old_external.update(pins["external_oleans"])
    modules = prior["modules"]
    completed = {}
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *libraries])))
    marker = state.with_suffix(".partial")
    marker.write_text(json.dumps(prior, sort_keys=True, indent=2)+"\n")
    marker.replace(state)

    def verify(name):
        source = paths[name]
        artifact = lib / source.relative_to(src).with_suffix(".olean")
        inputs = {dep: completed[dep]["olean_sha256"] for dep in sorted(deps[name])}
        cached = modules.get(name, {})
        if (cached.get("source_sha256") == digest(source) and cached.get("inputs") == inputs
                and artifact.is_file() and cached.get("olean_sha256") == digest(artifact)):
            return cached, "reused"
        record = compile_module(src, lib, logs, env, lean, paths, name, args.memory_mib)
        for expected in PRINT.findall(source.read_text()):
            if not any((t == expected or t.endswith("." + expected)) and set(axioms) <= STANDARD
                       for t, axioms in record["axioms"].items()):
                raise ValueError("Missing axiom report for " + expected + " in " + name)
        if name in roots and not record["axioms"]:
            raise ValueError("Selected root has no printed axiom report: " + name)
        record.update(inputs=inputs, olean_sha256=digest(artifact))
        return record, "checked"

    remaining = set(paths)
    active = {}
    with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while remaining or active:
            ready = sorted(n for n in remaining if deps[n] <= completed.keys())
            for name in ready[:args.jobs-len(active)]:
                remaining.remove(name)
                active[pool.submit(verify, name)] = name
            if not active:
                raise ValueError("Cyclic local imports: " + ", ".join(sorted(remaining)))
            ended, _ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
            for job in ended:
                name = active.pop(job)
                record, status = job.result()
                modules[name] = completed[name] = record
                marker.write_text(json.dumps(prior, sort_keys=True, indent=2)+"\n")
                marker.replace(state)
                print(f"[{len(completed)}/{len(paths)}] {status} {name}", flush=True)
    targets = {name: completed[name]["axioms"] for name in roots}
    if any(not axioms for axioms in targets.values()):
        raise ValueError("A selected root does not contain a checked axiom report.")
    result = {"pins": pins, "roots": targets, "modules": completed}
    if args.json:
        args.json.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    return result


@contextmanager
def exclusive(directory):
    with (directory/".check.lock").open("a") as handle:
        try:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as err:
            raise RuntimeError("Another checker owns this build directory.") from err
        yield


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    workspace = HERE.parent.parent
    default_repo = workspace if (workspace/"reductions").is_dir() else workspace/"open-math-agents"
    repo = Path(os.getenv("OMA_REPO", default_repo))
    choices = [repo/".oma/formal-conjectures", workspace/".tooling/formal-conjectures"]
    formal = next((p for p in choices if (p/"lean-toolchain").is_file()), choices[0])
    ap.add_argument("--root", action="append", help="Top-level Lean module; repeat for several targets.")
    ap.add_argument("--build", type=Path, help="New empty directory or a previous hash-checked build.")
    ap.add_argument("--json", type=Path)
    ap.add_argument("--bv-project", type=Path, default=os.getenv("BV_PROJECT"), required=not os.getenv("BV_PROJECT"))
    ap.add_argument("--repository", type=Path, default=repo)
    ap.add_argument("--formal-conjectures", type=Path, default=os.getenv("OMA_FC", formal))
    ap.add_argument("--lean", type=Path)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--memory-mib", type=int, default=2000)
    args = ap.parse_args()
    if args.jobs <= 0 or args.memory_mib <= 0:
        ap.error("Resource limits must be positive.")
    if args.build:
        args.build.mkdir(parents=True, exist_ok=True)
        with exclusive(args.build):
            build(args, args.build.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="goldbach-main-asymptotic-") as tmp:
            build(args, Path(tmp))


if __name__ == "__main__":
    main()
