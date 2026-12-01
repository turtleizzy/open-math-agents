#!/usr/bin/env python3
"""Check the largest complete consecutive prefix of generated A399669 blocks."""
import argparse
import json
import os
from pathlib import Path
import time
from check_witness_blocks import HERE, NS, WIDTH, START, cases, emit, group_name, header, compile_module, add_environment_options, check_tools


def source(src, count):
    name = 'WitnessPrefix'+str(count)
    groups, extra = divmod(count,25)
    imports = [group_name(g) for g in range(groups)]
    imports.extend(f'WitnessBlock{b:03d}' for b in range(count-extra,count))
    body = header(imports,'Consecutive verified witness blocks.')
    body += f'theorem shardedPrefix{count} (b : ℕ) (hb : b<{count}) : checkedBlock b := by\n'
    # All complete groups use a single shared implication.
    if groups:
        for g in range(groups):
            hi=25*g+24
            body += f'  by_cases h{g} : b≤{hi}\n  · exact checkedGroup{g} b (by omega) h{g}\n'
    if extra:
        body += cases(count-extra,count-1,2,lambda b:f'have e : b={b} := by omega\nsubst b\nexact checkedBlock{b:03d}')
    else:
        body += '  omega\n'
    limit=START+WIDTH*count-1
    label=f'witnesses_{limit}'
    body += f'''\ntheorem {label} : ∀ n : ℕ, 105<n → n≤{limit} →
    ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime :=
  of_checked_prefix {count} shardedPrefix{count}
'''
    emit(src/(name+'.lean'),body,[label])
    return name


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('directory',type=Path)
    ap.add_argument('counts',nargs='+',type=int)
    add_environment_options(ap)
    ap.add_argument('--stop-file',type=Path)
    args=ap.parse_args()
    w=args.directory.resolve()
    src,lib,logs=[w/x for x in ['src','lib','logs']]
    _,_,lean,_,libraries=check_tools(args)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[lib,*libraries])))
    report=w/'prefix-verdicts.json'
    done=json.loads(report.read_text()) if report.exists() else {}
    def check(name):
        if name in done and (lib/(name+'.olean')).exists():
            return
        rec=compile_module(src,lib,logs,env,lean,{name:src/(name+'.lean')},name,4900)
        if not rec['axioms'] or any(set(a)!={'propext','Classical.choice','Quot.sound'} for a in rec['axioms'].values()):
            raise RuntimeError(f'Unexpected axioms in {name}: {rec}')
        done[name]=rec
        report.write_text(json.dumps(done,indent=2,sort_keys=True)+'\n')
        print(f'{name}: {rec["seconds"]} s, {rec["peak_private_mib"]} MiB',flush=True)
    for count in sorted(set(args.counts)):
        if not 1<=count<=500:
            ap.error('Counts must be in 1..500.')
        while True:
            if args.stop_file and args.stop_file.exists():
                return
            verified=json.loads((w/'verified.json').read_text())
            if all(f'WitnessBlock{b:03d}' in verified for b in range(count)):
                break
            time.sleep(1)
        for g in range(count//25):
            check(group_name(g))
        check(source(src,count))


if __name__=='__main__':
    main()
