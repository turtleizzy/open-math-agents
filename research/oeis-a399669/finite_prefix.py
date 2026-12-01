#!/usr/bin/env python3
"""Emit a standalone Lean proof of the finite A399669 prefix in 200,000-index blocks."""
import argparse
import json
import os
from pathlib import Path
import shutil
import tempfile
from check_witness_blocks import BASIS, COMMON, HERE, HELPERS, NS, START, WIDTH, cases, make_common, primes_to, add_environment_options, check_tools, compile_module


def source_without_imports(path):
    return '\n'.join(line for line in path.read_text().splitlines()
                     if not line.startswith(('import ', '#print axioms '))) + '\n'


def render(count):
    if not 1 <= count <= 500:
        raise ValueError('Choose between 1 and 500 blocks.')
    with tempfile.TemporaryDirectory() as directory:
        scratch = Path(directory)
        make_common(scratch,primes_to(BASIS))
        files = [HELPERS/'PrimeBitmap.lean',*(HERE/(s+'.lean') for s in
                 ['FiniteWitnessCover','A399669OddSieve','FiniteIndexBlocks','FiniteBlockCertificate']),
                 scratch/(COMMON+'.lean')]
        source = 'import Mathlib\n\n'+''.join(source_without_imports(p)+'\n' for p in files)
    source += f'namespace {NS}\nopen A399669.OddSieve\nset_option Elab.async false\nset_option maxHeartbeats 0\nset_option maxRecDepth 90000\n\n'
    for b in range(count):
        start = START+WIDTH*b
        lo = max(0,start-745)
        width = start+WIDTH-lo
        off = start-lo
        source += f'''private theorem closed{b} : checkedBlock {b} :=
  checkedBlock_precomputed {b} {lo} {width} {off} (primeMaskFrom {lo} {width} commonDivisors)
    (quietBits {width} (primeMaskFrom {lo} {width} commonDivisors))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl rfl (by decide +kernel)

'''
    source += f'theorem prefixBlocks{count} (b : ℕ) (hb : b<{count}) : checkedBlock b := by\n'
    source += cases(0,count-1,2,lambda b:f'have e : b={b} := by omega\nsubst b\nexact closed{b}')
    limit=START+WIDTH*count-1
    source += f'''\ntheorem witnesses_{limit} : ∀ n : ℕ, 105<n → n≤{limit} →
    ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime :=
  of_checked_prefix {count} prefixBlocks{count}

end {NS}
#print axioms {NS}.witnesses_{limit}
'''
    return source


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('count',type=int)
    ap.add_argument('output',type=Path)
    ap.add_argument('--check',action='store_true',help='Kernel-check with only Mathlib in a fresh directory.')
    ap.add_argument('--verdict',type=Path,help='Write the standalone kernel verdict as JSON.')
    add_environment_options(ap)
    args=ap.parse_args()
    args.output.write_text(render(args.count))
    if args.check or args.verdict:
        _,_,lean,version,libraries=check_tools(args)
        with tempfile.TemporaryDirectory(prefix='a399669-prefix-') as tmp:
            work=Path(tmp)
            part=work/'WitnessPrefix.lean'
            shutil.copyfile(args.output,part)
            env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libraries)))
            rec=compile_module(work,work,work,env,lean,{'WitnessPrefix':part},'WitnessPrefix',4900)
        label=f'{NS}.witnesses_{START+WIDTH*args.count-1}'
        if rec['axioms']!={label:['Classical.choice','Quot.sound','propext']}:
            raise RuntimeError(f'Unexpected final axioms: {rec}')
        rec['lean']=version
        value=json.dumps(rec,indent=2,sort_keys=True)+'\n'
        print(value,end='')
        if args.verdict:
            args.verdict.write_text(value)
