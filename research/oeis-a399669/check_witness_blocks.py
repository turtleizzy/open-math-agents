#!/usr/bin/env python3
"""Generate and kernel-check all 500 odd-prime witness blocks for A399669.

The five sieve and witness modules are rebuilt before numeric checks. Generated
prime tables and both literal masks in every block are certified in Lean.
"""
import argparse
import concurrent.futures as cf
import hashlib
import json
import math
import os
import re
from pathlib import Path
import sys
import shutil

HERE = Path(__file__).resolve().parent
HELPERS = HERE.parent / 'GoldbachConjecture.goldbach.R2.H2.R1.H2'
sys.path.insert(0, str(HELPERS))
from check_full_finite import check_tools, compile_module

COUNT = 500
WIDTH = 200000
START = 106
BASIS = 14142
COMMON = 'WitnessDivisorTable'
NS = 'A399669.FiniteWitness'
OPTIONS = '''set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0

namespace A399669.FiniteWitness
open A399669.OddSieve
'''
TRANSLATE = bytes.maketrans(b'\x00\x01', b'01')


def primes_to(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[:2] = bytes(2)
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p + 1)
    return [p for p in range(3, n+1, 2) if sieve[p]]


def block_input(b, primes):
    start = START + WIDTH*b
    lo = max(0, start-745)
    length = start+WIDTH-lo
    marked = bytearray([1]) * length
    if lo == 0:
        marked[0] = 0
    for p in primes:
        first = max((p*p-1)//2, lo)
        j = first + (p//2-first) % p - lo
        if j < length:
            marked[j::p] = bytes((length-j-1)//p + 1)
    bits = int(marked[::-1].translate(TRANSLATE), 2)
    quiet = bits & ((((1 << length)-1) ^ bits) << 1)
    mask = ((1 << WIDTH)-1) << (start-lo)
    covered = 0
    for p in primes:
        if p // 2 >= 745:
            break
        covered |= quiet << (p//2)
    assert mask & covered == mask
    return lo, length, start-lo, bits, quiet


def header(imports, desc):
    return ''.join('import '+name+'\n' for name in imports)+'\n/-! '+desc+' -/\n'+OPTIONS


def emit(path, body, witnesses):
    path.write_text(body + '\nend '+NS+'\n' +
                    ''.join('#print axioms '+NS+'.'+q+'\n' for q in witnesses))


def make_common(src, primes):
    body = header(['FiniteBlockCertificate'], 'Shared certified odd divisor coordinates.')
    body += f'def commonDivisors : List ℕ := {list(p//2 for p in primes)}\n\n'
    body += f'theorem commonDivisors_ok : divisorCoords {BASIS} = commonDivisors := by decide +kernel\n'
    body += f'def candidateDivisors : List ℕ := {list(p//2 for p in primes if p//2<745)}\n'
    body += 'theorem candidateDivisors_ok : divisorCoords 1489 = candidateDivisors := by decide +kernel\n'
    body += '''theorem addCandidates_eq_shiftUnion (q : ℕ) :
    addCandidates q (List.range 745) = shiftUnion q candidateDivisors := by
  rw [addCandidates_filter,rangeCandidates_eq_divisors,candidateDivisors_ok]

theorem checkedBlock_precomputed (b lo width off bits quiet : ℕ)
    (hl : blockBase b = lo) (hw : blockWidth b = width) (ho : blockStart b-blockBase b = off)
    (hB : (2*(lo+width)+1).sqrt ≤ 14142)
    (hb : primeMaskFrom lo width commonDivisors = bits) (hq : quietBits width bits = quiet)
    (hcover : let T := (2^200000-1) <<< off; T &&& shiftUnion quiet candidateDivisors = T) :
    checkedBlock b := by
  apply checkedBlock_of_mask (b:=b) (bound:=14142) (bits:=bits) (ds:=commonDivisors) commonDivisors_ok
  · rw [hl,hw]
    exact hB
  · rw [hl,hw]
    exact hb
  · dsimp only
    rw [ho,hw,hq,addCandidates_eq_shiftUnion]
    exact hcover
'''
    emit(src/(COMMON+'.lean'), body, ['commonDivisors_ok', 'addCandidates_eq_shiftUnion'])


def block_name(b):
    return f'WitnessBlock{b:03d}'


def make_block(src, b, primes):
    lo, length, off, bits, quiet = block_input(b, primes)
    label = f'checkedBlock{b:03d}'
    body = header([COMMON], f'Numerical witnesses at indices {START+b*WIDTH} through {START+(b+1)*WIDTH-1}.')
    body += f'''
private def bits{b} : ℕ := 0x{bits:x}
private def quiet{b} : ℕ := 0x{quiet:x}

private theorem bits_ok{b} : primeMaskFrom {lo} {length} commonDivisors = bits{b} := by decide +kernel
private theorem quiet_ok{b} : quietBits {length} bits{b} = quiet{b} := by decide +kernel
private theorem cover_ok{b} :
    let T := (2^200000-1 : ℕ) <<< {off}
    T &&& shiftUnion quiet{b} candidateDivisors = T := by decide +kernel

theorem {label} : checkedBlock {b} :=
  checkedBlock_precomputed {b} {lo} {length} {off} bits{b} quiet{b}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    bits_ok{b} quiet_ok{b} cover_ok{b}
'''
    emit(src/(block_name(b)+'.lean'), body, [label])


def cases(lo, hi, ind, leaf):
    if lo == hi:
        return ''.join(' '*ind+line+'\n' for line in leaf(lo).splitlines())
    mid = (lo+hi)//2
    return (' '*ind + f'by_cases h{lo}_{hi} : b ≤ {mid}\n' +
            ' '*ind+'·\n'+cases(lo,mid,ind+2,leaf)+
            ' '*ind+'·\n'+cases(mid+1,hi,ind+2,leaf))


def group_name(g):
    return f'WitnessGroup{g:02d}'


def make_groups(src):
    for g in range(20):
        lo, hi = g*25, g*25+24
        body = header([block_name(b) for b in range(lo,hi+1)], f'Combine block certificates {lo} through {hi}.')
        label = 'checkedGroup'+str(g)
        body += f'theorem {label} (b : ℕ) (hl : {lo} ≤ b) (hh : b ≤ {hi}) : checkedBlock b := by\n'
        body += cases(lo, hi, 2, lambda b: f'have e : b={b} := by omega\nsubst b\nexact checkedBlock{b:03d}')
        emit(src/(group_name(g)+'.lean'), body, [label])
    body = header([group_name(g) for g in range(20)], 'Full finite catalogue witness predicate through 100000105.')
    body += 'theorem checkedPrefix500 (b : ℕ) (hh : b<500) : checkedBlock b := by\n'
    def dispatch(lo, hi, ind):
        if lo == hi:
            return ' '*ind+f'exact checkedGroup{lo} b (by omega) (by omega)\n'
        mid = (lo+hi)//2
        return (' '*ind+f'by_cases h{lo}_{hi} : b ≤ {25*mid+24}\n'+' '*ind+'·\n'+dispatch(lo,mid,ind+2)+
                ' '*ind+'·\n'+dispatch(mid+1,hi,ind+2))
    body += dispatch(0, 19, 2)
    body += '''\ntheorem witnesses_100000105 : ∀ n : ℕ, 105<n → n≤100000105 →
    ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime :=
  of_checked_prefix 500 checkedPrefix500
'''
    emit(src/'WitnessHundredMillion.lean', body, ['checkedPrefix500', 'witnesses_100000105'])


def add_environment_options(parser):
    workspace = HERE.parents[1]
    repository = workspace if (workspace/'reductions').is_dir() else workspace/'open-math-agents'
    candidates = [repository/'.oma/formal-conjectures',workspace/'.tooling/formal-conjectures']
    formal = next((p for p in candidates if (p/'lean-toolchain').exists()),candidates[0])
    parser.add_argument('--formal-conjectures',type=Path,default=os.environ.get('OMA_FC',formal))
    parser.add_argument('--lean',type=Path)
    parser.set_defaults(repository=repository)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('--jobs', type=int, default=6)
    parser.add_argument('--memory-mib', type=int, default=4900)
    parser.add_argument('--library', type=Path, action='append', default=[])
    add_environment_options(parser)
    parser.add_argument('--stop-file',type=Path,help='Finish the current batch and pause further checks when this file exists.')
    parser.add_argument('--pilot', action='store_true')
    parser.add_argument('--generate-only', action='store_true')
    a = parser.parse_args()
    w = a.directory.resolve()
    src, lib, logs = (w/x for x in ['src','lib','logs'])
    for d in [src,lib,logs]:
        d.mkdir(parents=True, exist_ok=True)
    prerequisites = ['PrimeBitmap','FiniteWitnessCover','A399669OddSieve','FiniteIndexBlocks','FiniteBlockCertificate']
    for name in prerequisites:
        origin = (HELPERS if name == 'PrimeBitmap' else HERE)/(name+'.lean')
        shutil.copyfile(origin,src/origin.name)
    primes = primes_to(BASIS)
    assert BASIS == math.isqrt(2*(START+WIDTH*COUNT)+1)
    make_common(src, primes)
    order = [499,0] if a.pilot else [499,0,*range(1,499)]
    for b in order:
        make_block(src,b,primes)
    if not a.pilot:
        make_groups(src)
    if a.generate_only:
        return
    _,_,lean,_,libraries = check_tools(a)
    libs = [lib,*a.library,*libraries]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,libs)))
    sources = {p.stem:p for p in src.glob('*.lean')}
    reports = w/'verified.json'
    done = json.loads(reports.read_text()) if reports.exists() else {}
    def compile_one(name):
        source = sources[name]
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        parents = re.findall(r'^import (\w+)$',source.read_text(),re.M)
        inputs = {p:done[p]['olean_sha256'] for p in parents if p in sources}
        compiled = lib/(name+'.olean')
        cache = done.get(name,{})
        if (compiled.exists() and cache.get('source_sha256') == digest and cache.get('parents') == inputs and
                cache.get('olean_sha256') == hashlib.sha256(compiled.read_bytes()).hexdigest()):
            return name, cache
        rec = compile_module(src,lib,logs,env,lean,sources,name,a.memory_mib)
        rec['parents'] = inputs
        rec['olean_sha256'] = hashlib.sha256(compiled.read_bytes()).hexdigest()
        if not rec['axioms']:
            raise ValueError('Missing axiom record for '+name)
        return name, rec
    def save(item):
        name,rec = item
        done[name] = rec
        tmp = reports.with_suffix('.partial')
        tmp.write_text(json.dumps(done, indent=2,sort_keys=True)+'\n')
        tmp.replace(reports)
        print(f'{len(done)} {name}: {rec["seconds"]}s {rec["peak_private_mib"]} MiB', flush=True)
    for name in [*prerequisites,COMMON]:
        save(compile_one(name))
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        for names in [[block_name(b) for b in order], *([] if a.pilot else [[group_name(g) for g in range(20)],['WitnessHundredMillion']])]:
            if a.stop_file and a.stop_file.exists():
                return
            it = iter(names)
            pending = {pool.submit(compile_one,n) for n in list(names[:a.jobs])}
            for _ in range(min(a.jobs,len(names))):
                next(it)
            while pending:
                finished,pending = cf.wait(pending,return_when=cf.FIRST_COMPLETED)
                for job in finished:
                    save(job.result())
                    nxt = next(it,None)
                    if nxt is not None and not (a.stop_file and a.stop_file.exists()):
                        pending.add(pool.submit(compile_one,nxt))


if __name__ == '__main__':
    main()
