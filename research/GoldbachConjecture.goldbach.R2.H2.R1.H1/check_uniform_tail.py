#!/usr/bin/env python3
"""Rebuild the fixed-base transfer, Euler bounds and harmonic identities from pinned imports."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_main_patterns import CATALOGUE_PIN, FORMAL_PIN, HERE, REDUCTIONS, STANDARD, WEIGHTED, check_tools, compile_module

STATIC = (
    "Convolution", "ConvolutionSums", "ConvolutionMoment", "ConvolutionEuler",
    "ConvolutionTail", "ConvolutionProject", "Cutoff", "MainFiniteWeights",
    "UniformKernel", "UniformTransfer", "MoebiusTransfer", "BaseEuler", "BaseAbsolute", "BaseMoment",
)

def rebuild(args, work):
    repo, _, lean, version, libraries = check_tools(args)
    src, lib, logs = (work / part for part in ("src", "lib", "logs"))
    for directory in (src, lib, logs):
        directory.mkdir()
    reductions = src / "OMAReductions"
    reductions.mkdir()
    for suffix in ("R2", "R2.H2.R1"):
        problem = "GoldbachConjecture.goldbach." + suffix
        relative = "reductions/" + problem + ".lean"
        checkout = repo / relative
        data = checkout.read_bytes() if checkout.is_file() else b""
        if hashlib.sha256(data).hexdigest() != REDUCTIONS[suffix]:
            data = subprocess.check_output(["git", "-C", repo, "show", CATALOGUE_PIN + ":" + relative],
                                           env=dict(os.environ, GIT_NO_LAZY_FETCH="1"))
        if hashlib.sha256(data).hexdigest() != REDUCTIONS[suffix]:
            raise ValueError(f"Catalogue source mismatch for {problem}")
        (reductions / ("R_" + problem.replace(".", "_") + ".lean")).write_bytes(data)
    for name in STATIC:
        shutil.copyfile(HERE / (name + ".lean"), src / (name + ".lean"))
    shutil.copyfile(WEIGHTED / "FiniteLog.lean", src / "FiniteLog.lean")
    paths = {".".join(p.relative_to(src).with_suffix("").parts): p for p in src.rglob("*.lean")}
    deps = {name: set(re.findall(r"^import\s+([\w.]+)", p.read_text(), re.M)) for name, p in paths.items()}
    for name, imports in deps.items():
        missing = [i for i in imports if i not in paths and not i.startswith(("Mathlib", "FormalConjectures"))]
        if missing:
            raise ValueError(f"Missing imports in {name}: {missing}")
        imports.intersection_update(paths)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [lib, *libraries])))
    pending, done, active = set(paths), {}, {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or active:
            for name in sorted(n for n in pending if deps[n] <= done.keys())[:args.jobs-len(active)]:
                pending.remove(name)
                active[pool.submit(compile_module, src, lib, logs, env, lean, paths, name, args.memory_mib)] = name
            if not active:
                raise ValueError(f"Cycle among {pending}")
            finished, _ = wait(active, return_when=FIRST_COMPLETED)
            for future in finished:
                name = active.pop(future)
                done[name] = future.result()
                print(f"[{len(done)}/{len(paths)}] {name}", flush=True)
    targets = {}
    for name in ("UniformKernel", "UniformTransfer", "MoebiusTransfer", "BaseEuler", "BaseAbsolute", "BaseMoment"):
        expected = re.findall(r"^#print axioms ([\w.]+)$", paths[name].read_text(), re.M)
        for parsed in expected:
            candidates = [full for full in done[name]["axioms"] if full == parsed or full.endswith("." + parsed)]
            if len(candidates) != 1:
                raise ValueError(f"Incomplete axiom audit for {name}.{parsed}")
            full = candidates[0]
            axioms = done[name]["axioms"][full]
            if set(axioms) - STANDARD:
                raise ValueError(f"Unexpected axioms for {full}")
            targets[full] = axioms
    return dict(lean=version, formal_commit=FORMAL_PIN, catalogue_commit=CATALOGUE_PIN,
                modules=done, targets=targets)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    root = HERE.parent.parent
    repo = root if (root/"reductions").is_dir() else root/"open-math-agents"
    ap.add_argument("--repository", type=Path, default=repo)
    ap.add_argument("--formal-conjectures", type=Path, default=root/".tooling/formal-conjectures")
    ap.add_argument("--lean", type=Path)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--memory-mib", type=int, default=1500)
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()
    if args.jobs < 1 or args.memory_mib < 1:
        ap.error("resource limits must be positive")
    with tempfile.TemporaryDirectory(prefix="goldbach-uniform-") as directory:
        result = rebuild(args, Path(directory))
    if args.json:
        args.json.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(f"Verified {len(result['targets'])} declarations in a fresh build.")

if __name__ == "__main__":
    main()
