#!/usr/bin/env python3
"""Verify the research inputs and regenerate the exact hundred-million proof."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
MANIFEST = HERE/"hundred-million-sources.json"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def require(path, expected):
    actual=digest(path.read_bytes())
    if actual != expected:
        raise ValueError(f"{path}: expected {expected}, found {actual}")

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--regenerate",action="store_true")
    ap.add_argument("--catalogue-repository",type=Path)
    ap.add_argument("--pending-repository",type=Path)
    ap.add_argument("--audit",type=Path,help="Compare an independent check_main_patterns.py JSON report")
    args=ap.parse_args()
    man=json.loads(MANIFEST.read_text())
    for name, expected in man["inputs"].items():
        require(RESEARCH/name, expected)
    for name, expected in man.get("verdicts",{}).items():
        require(HERE/name,expected)
    require(HERE/"AB6162Arithmetic.lean",man["pending_H2"]["sha256"])
    local={Path(path).stem:sha for path,sha in man["inputs"].items() if path.endswith(".lean")}
    expected=dict(man["generated_sources"])
    for name in man["compiled_sources"]:
        if name in local:
            expected[name]=local[name]
    for desc in man["project_sources"]:
        if desc["source"]=="public catalogue":
            name="OMAReductions.R_"+Path(desc["path"]).stem.replace(".","_")
            expected[name]=desc["sha256"]
    if expected!=man["compiled_sources"]:
        raise ValueError("The compilation inventory disagrees with the input and generated sources")
    for item in man["project_sources"]:
        repo=args.catalogue_repository if item["source"]=="public catalogue" else args.pending_repository
        if repo is None:
            continue
        env=dict(os.environ,GIT_NO_LAZY_FETCH="1")
        actual=subprocess.check_output(["git","-C",repo,"ls-tree",item["revision"],item["path"]],env=env,text=True)
        fields=actual.split()
        if len(fields)!=4 or fields[2]!=item["git_blob"] or fields[3]!=item["path"]:
            raise ValueError(f'Unexpected Git tree entry for {item["path"]} at {item["revision"]}')
        if "bundled_path" in item:
            data=(RESEARCH/item["bundled_path"]).read_bytes()
        elif (repo/item["path"]).is_file() and digest((repo/item["path"]).read_bytes())==item["sha256"]:
            data=(repo/item["path"]).read_bytes()
        else:
            data=subprocess.check_output(["git","-C",repo,"cat-file","blob",item["git_blob"]],env=env)
        git_blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        if git_blob!=item["git_blob"] or digest(data)!=item["sha256"]:
            raise ValueError(f'Unexpected source bytes for {item["path"]} at {item["revision"]}')
    if args.regenerate:
        with tempfile.TemporaryDirectory(prefix="goldbach-hundred-million-audit-") as td:
            directory=Path(td)
            gen=directory/"generated"
            env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1")
            subprocess.run([sys.executable,HERE/"generate_main_patterns.py","--directory",gen],check=True,env=env)
            actual={p.stem:digest(p.read_bytes()) for p in gen.glob("*.lean")}
            if actual!=man["generated_sources"]:
                raise ValueError("Regenerated numerical sources differ from the manifest")
            report=directory/"integers.json"
            subprocess.run([sys.executable,HERE/"audit_main_patterns.py",gen,"--json",report],check=True,env=env)
            if json.loads(report.read_text())!=json.loads((HERE/"hundred-million-integer-audit.json").read_text()):
                raise ValueError("The independent integer audit changed")
            subprocess.run([sys.executable,HERE/"prepare_pattern_submission.py",directory],check=True,env=env)
            require(directory/man["pending_H3"]["path"],man["pending_H3"]["sha256"])
    for number in (2,3):
        file=HERE/f"pr140557-H{number}-verdict.json"
        if file.name in man.get("verdicts",{}):
            verdict=json.loads(file.read_text())
            target=f"OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H{number}"
            if verdict.get("verdict") != "accepted" or verdict.get("target") != target or verdict.get("errors"):
                raise ValueError(f"The project checker did not accept {target}")
    audit=args.audit
    if audit is None and "hundred-million-kernel-audit.json" in man.get("verdicts",{}):
        audit=HERE/"hundred-million-kernel-audit.json"
    if audit:
        report=json.loads(audit.read_text())
        actual={name:record["source_sha256"] for name,record in report["modules"].items()}
        if actual!=man["compiled_sources"]:
            raise ValueError("The independent compiled source inventory differs from the manifest")
        for name,thm in man["targets"].items():
            if set(report["modules"][name]["axioms"].get(thm,[]))!={"propext","Classical.choice","Quot.sound"}:
                raise ValueError(f"Missing final standard-axiom report for {thm}")
    print(f'Verified {len(man["inputs"])} static inputs and {len(man["compiled_sources"])} recorded module digests.')

if __name__=="__main__":
    main()
