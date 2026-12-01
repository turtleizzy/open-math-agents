#!/usr/bin/env python3
"""Create the finite integer data used by the main-term prime-factor bounds."""
from argparse import ArgumentParser
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
from generate_main_lanes import coefficients

LAST = 1006
PRIMES = [p for p in range(2, LAST+1) if all(p % q for q in range(2, isqrt(p)+1))]
SMALL = [3, 5, 7, 11, 13]
MASKS = [2*prod(p for i,p in enumerate(SMALL) if mask & (1 << i)) for mask in range(32)]

@cache
def row(d):
    if d:
        gain, debit = coefficients(d)
        weight = gain-debit
    else:
        weight = 0
    owner = next((p for p in PRIMES if p >= 17 and d and d%p == 0), 1)
    return weight, owner, d in PRIMES

def interval_tree(items, leaf, test, indent='  '):
    if len(items) == 1:
        return [indent+leaf(items[0])]
    mid = len(items)//2
    threshold = items[mid]
    lines = [indent+test(threshold)]
    for subset in [items[:mid], items[mid:]]:
        nested = interval_tree(subset, leaf, test, indent+'  ')
        nested[0] = indent+'· '+nested[0].lstrip()
        lines += nested
    return lines

def table_sources(out):
    tmpl = ['import MainPattern', '', 'namespace OMA.GoldbachMainTerm', '',
            'set_option Elab.async false', 'set_option maxRecDepth 30000',
            'set_option maxHeartbeats 0', '']
    rows = [row(d) for d in range(LAST+1)]
    packed = 0
    for d,(w,owner,prime) in enumerate(rows):
        assert 0 <= w+160000 < 2**19 and 0 <= owner < 1024
        packed += (w+160000+(owner<<19)+(prime<<29)) << (30*d)
    table = tmpl + [f'private def packedRows : ℕ := {hex(packed)}','',
              'def patternRow (d : ℕ) : ℤ × ℕ × Bool :=',
              '  let lane := packedRows >>> (30*d)',
              '  ((lane % 524288 : ℕ) - (160000:ℤ),(lane >>> 19) % 1024,lane.testBit 29)','',
              'def PatternRowOK (d : ℕ) : Prop := (patternRow d).1 = signedCoeff d ∧',
              '    (patternRow d).2.1 ∣ d ∧ (patternRow d).2.2 = decide d.Prime',
              '', 'instance (d : ℕ) : Decidable (PatternRowOK d) := by unfold PatternRowOK; infer_instance',
              '', 'end OMA.GoldbachMainTerm', '']
    (out/'MainPatternRows.lean').write_text('\n'.join(table))
    chunks = [list(range(j, min(j+64, LAST+1))) for j in range(0,LAST+1,64)]
    for index, ds in enumerate(chunks):
        name=f'{index:02d}'
        lines = ['import MainPatternRows',*tmpl[1:]]
        for d in ds:
            lines += [f'private theorem row{d} : PatternRowOK {d} := by decide +kernel']
        lines += ['', f'theorem patternRows{name} {{d : ℕ}} (hL : {ds[0]} ≤ d) (hU : d ≤ {ds[-1]}) : PatternRowOK d := by',
                  '  interval_cases d']+[f'  · exact row{d}' for d in ds]+['', 'end OMA.GoldbachMainTerm','']
        (out/f'MainPatternRows{name}.lean').write_text('\n'.join(lines))
    lines = [f'import MainPatternRows{i:02d}' for i in range(len(chunks))]+tmpl[1:]
    lines += [f'theorem patternRow_correct {{d : ℕ}} (h : d ≤ {LAST}) : PatternRowOK d := by']
    lines += interval_tree(list(range(len(chunks))),
        lambda i: f'exact patternRows{i:02d} (by omega) (by omega)',
        lambda i: f'by_cases h{64*i} : d < {64*i}')
    lines += ['', 'end OMA.GoldbachMainTerm', '', '#print axioms OMA.GoldbachMainTerm.patternRow_correct', '']
    (out/'MainPatternTable.lean').write_text('\n'.join(lines))

@cache
def eligible_factors(d):
    return [p for p in PRIMES if p >= 17 and d%p == 0]


@cache
def bounds(L, U, b):
    base = 0
    columns = {p: 0 for p in PRIMES if 17 <= p <= U}
    for d in range(1,U+1,2):
        if gcd(b,d) != 1:
            continue
        w, owner, _ = row(d)
        if d > L:
            w = min(w,0)
        base += w
        if w > 0:
            for p in eligible_factors(d):
                columns[p] += w
        elif w < 0 and owner != 1:
            columns[owner] += w
    M = max([0, *columns.values()])
    K = 0
    while (U+1)**8 > (b*17*19**K)**3 and 100000000 >= b*17*19**K:
        K += 1
    return K,M,base-K*M


def bands():
    L=58
    while L <= LAST:
        def accepted(U):
            return all(bounds(L,U,b)[2] > 160000 for b in MASKS)
        if not accepted(L):
            raise ValueError(f'No margin at cutoff {L}')
        lo,hi=L,LAST+1
        while lo+1 < hi:
            mid=(lo+hi)//2
            if accepted(mid):
                lo=mid
            else:
                hi=mid
        yield L,lo
        L=lo+1


def band_sources(out):
    groups = list(bands())
    masks = sorted(MASKS)
    per_shard = 8
    masking = [masks[j:j+per_shard] for j in range(0,len(masks),per_shard)]
    header = ['', 'namespace OMA.GoldbachMainTerm', 'open Finset', '',
              'set_option Elab.async false', 'set_option maxRecDepth 30000',
              'set_option maxHeartbeats 0', '']
    for i, (L,U) in enumerate(groups):
        name = f'{i:02d}'
        parts = []
        for j, subset in enumerate(masking):
            part = f'MainPatternGuards{name}_{j}'
            lines = ['import MainPatternPredicates', *header]
            for b in subset:
                K,M,_ = bounds(L,U,b)
                lines += [f'theorem patternGuard{name}_{b} : RegionOK {L} {U} {b} {K} {M} := by decide +kernel']
            lines += ['', 'end OMA.GoldbachMainTerm', '',
                      f'#print axioms OMA.GoldbachMainTerm.patternGuard{name}_{subset[-1]}', '']
            (out/f'{part}.lean').write_text('\n'.join(lines))
            parts.append(part)
        lines = [*(f'import {part}' for part in parts), 'import MainPatternRange', 'import MainPatternChecks', *header]
        lines += [f'theorem patternBand{name} {{n b : ℕ}} (hn : 0 < n) (hN : n ≤ 100000000)',
                  f'    (hL : {L} ≤ mainCut n) (hU : mainCut n ≤ {U}) (hb : b = n.gcd 30030)',
                  '    (hm : b ∈ smallMasks) :',
                  '    (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),',
                  '      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by',
                  '  simp only [smallMasks,mem_insert,mem_singleton] at hm',
                  '  rcases hm with '+' | '.join(['rfl']*len(masks))]
        for b in masks:
            lines += [f'  · exact region_certifies hn hN hL hU (by decide) hb patternGuard{name}_{b}']
        lines += ['', 'end OMA.GoldbachMainTerm','']
        (out/f'MainPatternBand{name}.lean').write_text('\n'.join(lines))
    lines = [f'import MainPatternBand{i:02d}' for i in range(len(groups))]
    lines += ['import MainPeriodic','','namespace OMA.GoldbachMainTerm','',
              'theorem main_term_through_hundred_million {n : ℕ} (hn : 50000 < n) (hN : n ≤ 100000000)',
              '    (he : Even n) : mainStatement n := by',
              '  obtain ⟨hstart,hstop⟩ := cutoff_hundred_million hn hN',
              '  have hm := gcd_mem_smallMasks he']
    lines += interval_tree(list(range(len(groups))),
        lambda i:f'exact patternBand{i:02d} (by omega) hN (by omega) (by omega) rfl hm',
        lambda i:f'by_cases h{groups[i][0]} : mainCut n < {groups[i][0]}')
    lines += ['', 'end OMA.GoldbachMainTerm', '', '#print axioms OMA.GoldbachMainTerm.main_term_through_hundred_million','']
    (out/'MainTermHundredMillion.lean').write_text('\n'.join(lines))
    print(f'{len(groups)} cutoff intervals, {len(groups)*len(masks)} mask certificates; '
          f'least certified integer margin {min(bounds(L,U,b)[2]-160000 for L,U in groups for b in masks)}')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--directory',type=Path,required=True)
    args=parser.parse_args()
    args.directory.mkdir(parents=True,exist_ok=True)
    table_sources(args.directory)
    band_sources(args.directory)

if __name__=='__main__':
    main()
