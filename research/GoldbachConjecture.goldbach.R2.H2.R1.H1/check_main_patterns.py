#!/usr/bin/env python3
"""Rebuild the prime-factor certificate through 100,000,000 from its source."""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
WEIGHTED = HERE.with_name("GoldbachConjecture.goldbach.R2.H2.R1.H2")
sys.path.insert(0, str(WEIGHTED))
from check_full_finite import CATALOGUE_PIN, FORMAL_PIN, REDUCTIONS, STANDARD, check_tools

STATIC = ("Cutoff","MainFiniteWeights","MainLanes","MainPeriodic","MainPattern","MainPatternRange",
          "MainPatternPredicates","MainPatternChecks","MainPatternProject")
TARGETS = {"MainTermHundredMillion": "OMA.GoldbachMainTerm.main_term_through_hundred_million",
           "MainPatternProject": "OMA.GoldbachMainTerm.project_main_term_of_hundred_million_tail"}


def prepare(src, repo):
    reductions = src / "OMAReductions"
    reductions.mkdir()
    for suffix in ("R2", "R2.H2.R1"):
        problem = "GoldbachConjecture.goldbach." + suffix
        relative = "reductions/" + problem + ".lean"
        candidate = repo / relative
        expected = REDUCTIONS[suffix]
        if candidate.is_file() and hashlib.sha256(candidate.read_bytes()).hexdigest() == expected:
            data = candidate.read_bytes()
        else:
            data = subprocess.check_output(["git", "-C", repo, "show", CATALOGUE_PIN+":"+relative],
                                         env=dict(os.environ,GIT_NO_LAZY_FETCH="1"))
        if hashlib.sha256(data).hexdigest() != expected:
            raise ValueError(f"Unexpected contents of {relative} at {CATALOGUE_PIN}")
        (reductions / ("R_"+problem.replace(".", "_")+".lean")).write_bytes(data)
    for name in STATIC:
        shutil.copyfile(HERE/(name+".lean"), src/(name+".lean"))
    shutil.copyfile(WEIGHTED/"FiniteLog.lean", src/"FiniteLog.lean")
    subprocess.run([sys.executable,HERE/"generate_main_patterns.py","--directory",src],check=True)
    return {".".join(p.relative_to(src).with_suffix("").parts): p for p in src.rglob("*.lean")}


def compile_module(src, lib, logs, env, lean, paths, name, cap_mib):
    path=paths[name]
    out=(lib/path.relative_to(src)).with_suffix(".olean")
    out.parent.mkdir(parents=True,exist_ok=True)
    log=logs/(name+".txt")
    started=time.monotonic()
    peak=0
    with log.open("w") as stream:
        child=subprocess.Popen([lean,"-j1","-R",src,"-o",out,path],
                               stdout=stream,stderr=subprocess.STDOUT,env=env)
        try:
            while child.poll() is None:
                try:
                    fields=Path(f"/proc/{child.pid}/status").read_text().splitlines()
                    kib=sum(int(x.split()[1]) for x in fields if x.startswith(("RssAnon:","VmSwap:")))
                    peak=max(peak,kib)
                    if kib>1024*cap_mib:
                        raise RuntimeError(f"{name} exceeded {cap_mib} MiB private memory")
                except FileNotFoundError:
                    pass
                time.sleep(0.25)
        finally:
            if child.poll() is None:
                child.terminate()
                try:
                    child.wait(2)
                except subprocess.TimeoutExpired:
                    child.kill()
                    child.wait()
    text=log.read_text()
    if child.returncode:
        raise RuntimeError(f"{name} failed: {text[-3000:]}")
    if "sorryAx" in text or "declaration uses `sorry`" in text:
        raise ValueError(f"{name} reports an incomplete proof")
    reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
    axioms={thm:sorted(a.strip() for a in names.split(",")) for thm,names in reports}
    if any(set(names)-STANDARD for names in axioms.values()):
        raise ValueError(f"{name} uses unexpected axioms: {axioms}")
    return dict(source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                seconds=round(time.monotonic()-started,2),peak_private_mib=(peak+1023)//1024,
                axioms=axioms)


def build(args, directory):
    repo, _, lean, version, libraries = check_tools(args)
    src, lib, logs = [directory/name for name in ("src","lib","logs")]
    for folder in (src,lib,logs):
        folder.mkdir()
    paths = prepare(src,repo)
    deps = {}
    def visit(name):
        if name in deps:
            return
        imports = re.findall(r"^import\s+([\w.]+)",paths[name].read_text(),re.M)
        deps[name] = {imp for imp in imports if imp in paths}
        for imp in imports:
            if imp not in paths and not imp.startswith(("Mathlib","FormalConjectures")):
                raise ValueError(f"Missing {imp} from {name}")
        for imp in deps[name]:
            visit(imp)
    for name in TARGETS:
        visit(name)
    remaining = set(deps)
    done = {}
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[lib,*libraries])))
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        active = {}
        while remaining or active:
            ready = sorted(name for name in remaining if deps[name] <= done.keys())
            for name in ready[:args.jobs-len(active)]:
                remaining.remove(name)
                active[pool.submit(compile_module,src,lib,logs,env,lean,paths,name,args.memory_mib)] = name
            if not active:
                raise ValueError(f"Dependency cycle among {sorted(remaining)}")
            finished, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for future in finished:
                name = active.pop(future)
                done[name] = future.result()
                print(f'[{len(done)}/{len(deps)}] {name}: {done[name]["seconds"]:.1f}s, '
                      f'{done[name]["peak_private_mib"]} MiB private',flush=True)
    for name, target in TARGETS.items():
        if set(done[name]["axioms"].get(target,[])) != STANDARD:
            raise ValueError(f"Missing expected axiom report for {target}")
    return dict(lean=version,formal_commit=FORMAL_PIN,catalogue_commit=CATALOGUE_PIN,
                modules=done,targets=TARGETS,first_even=50002,last_even=100000000)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    root=HERE.parent.parent
    repository=root if (root/"reductions").is_dir() else root/"open-math-agents"
    ap.add_argument("--repository",type=Path,default=repository)
    ap.add_argument("--formal-conjectures",type=Path,default=root/".tooling"/"formal-conjectures")
    ap.add_argument("--lean",type=Path)
    ap.add_argument("--jobs",type=int,default=2)
    ap.add_argument("--memory-mib",type=int,default=1800)
    ap.add_argument("--build-dir",type=Path)
    ap.add_argument("--json",type=Path)
    args=ap.parse_args()
    if args.jobs<1 or args.memory_mib<1:
        ap.error("worker count and memory must be positive")
    if args.build_dir:
        args.build_dir.mkdir(parents=True,exist_ok=False)
        report=build(args,args.build_dir.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="goldbach-patterns-") as name:
            report=build(args,Path(name))
    if args.json:
        args.json.write_text(json.dumps(report,sort_keys=True,indent=2)+"\n")
    print("Both exact theorems verified with the standard axioms.")

if __name__=="__main__":
    main()
