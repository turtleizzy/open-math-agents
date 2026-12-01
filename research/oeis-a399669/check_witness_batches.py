#!/usr/bin/env python3
"""Combine 25 literal-mask checks per Lean process, keeping every original proof."""
import argparse
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
from check_witness_blocks import (COMMON, NS, WIDTH, START, add_environment_options, check_tools,
                                  compile_module, group_name, block_name, header, emit)
from check_witness_prefix import source as prefix_source


def batch_name(g):
    return f'WitnessBatch{g:02d}'


def prepare(src,g):
    name=batch_name(g)
    body='import '+COMMON+'\n\n'
    paths=[src/(block_name(b)+'.lean') for b in range(25*g,25*g+25)]
    paths.append(src/(group_name(g)+'.lean'))
    for p in paths:
        body+='\n'.join(line for line in p.read_text().splitlines() if not line.startswith('import '))+'\n\n'
    (src/(name+'.lean')).write_text(body)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('--first-group',type=int,default=0,
                    help='Earlier groups were already built as individual block modules.')
    ap.add_argument('--jobs',type=int,default=6)
    ap.add_argument('--memory-mib',type=int,default=4900)
    ap.add_argument('--stop-file',type=Path)
    add_environment_options(ap)
    a=ap.parse_args()
    w=a.directory.resolve()
    src,lib,logs=[w/x for x in ['src','lib','logs']]
    if not 0<=a.first_group<20 or a.jobs<1:
        ap.error('Need first group in 0..19 and at least one worker.')
    _,_,lean,_,libraries=check_tools(a)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[lib,*libraries])))
    report=w/'batches.json'
    done=json.loads(report.read_text()) if report.exists() else {}
    old=json.loads((w/'prefix-verdicts.json').read_text()) if a.first_group else {}
    for g in range(a.first_group):
        if group_name(g) not in old or not (lib/(group_name(g)+'.olean')).exists():
            raise ValueError('Missing checked initial group '+group_name(g))
    for g in range(a.first_group,20):
        prepare(src,g)
    def check(name):
        p=src/(name+'.lean')
        dependencies=[line.split()[1] for line in p.read_text().splitlines() if line.startswith('import ')]
        parent_hashes={n:hashlib.sha256((lib/(n+'.olean')).read_bytes()).hexdigest() for n in dependencies}
        h=hashlib.sha256(p.read_bytes()).hexdigest()
        op=lib/(name+'.olean')
        cached=done.get(name,{})
        if (cached.get('source_sha256')==h and cached.get('parents')==parent_hashes and op.exists() and
                hashlib.sha256(op.read_bytes()).hexdigest()==cached.get('olean_sha256')):
            return name,cached
        rec=compile_module(src,lib,logs,env,lean,{name:p},name,a.memory_mib)
        if not rec['axioms'] or any(set(x)!={'propext','Classical.choice','Quot.sound'} for x in rec['axioms'].values()):
            raise RuntimeError(f'Unexpected axiom set in {name}.')
        rec['parents']=parent_hashes
        rec['olean_sha256']=hashlib.sha256(op.read_bytes()).hexdigest()
        return name,rec
    def record(kv):
        n,rec=kv
        done[n]=rec
        partial=report.with_suffix('.partial')
        partial.write_text(json.dumps(done,indent=2,sort_keys=True)+'\n')
        partial.replace(report)
        print(f'{n}: {rec["seconds"]} s {rec["peak_private_mib"]} MiB',flush=True)
    def stop():
        return a.stop_file is not None and a.stop_file.exists()
    def save_prefix(k):
        name=prefix_source(src,k*25)
        path=src/(name+'.lean')
        text=path.read_text()
        for g in range(a.first_group,k):
            text=text.replace('import '+group_name(g)+'\n','import '+batch_name(g)+'\n')
        new=name+'Batched'
        (src/(new+'.lean')).write_text(text)
        record(check(new))
    next_prefix=a.first_group+1
    pool=cf.ThreadPoolExecutor(max_workers=a.jobs)
    with pool:
        queue=iter(range(a.first_group,20))
        waiting=set()
        while not stop():
            while len(waiting)<a.jobs:
                g=next(queue,None)
                if g is None:
                    break
                waiting.add(pool.submit(check,batch_name(g)))
            if not waiting:
                break
            finished,waiting=cf.wait(waiting,return_when=cf.FIRST_COMPLETED)
            for f in finished:
                record(f.result())
            upto=next_prefix
            while upto<=20 and batch_name(upto-1) in done:
                upto+=1
            if upto>next_prefix:
                save_prefix(upto-1)
                next_prefix=upto
        for f in cf.as_completed(waiting):
            record(f.result())


if __name__=='__main__':
    main()
