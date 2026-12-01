#!/usr/bin/env python3
"""Calculate exact packed certificates for the original Goldbach main term through one million."""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIRST = 25001
LAST = 500000
BITS = 23
BASE = 1 << BITS
HIGH = 1 << (BITS-1)
SCALE = 160000
BLOCK_LIMIT = 2048


def runs():
    lower = FIRST
    while lower <= LAST:
        start_n = 2*lower
        q = isqrt(isqrt(start_n))
        D = isqrt(start_n//q)
        # floor fourth root and main cutoff must both remain constant throughout each window.
        next_j = min(((q+1)**4+1)//2, (q*(D+1)**2+1)//2, lower+BLOCK_LIMIT, LAST+1)
        assert next_j > lower
        yield lower, next_j-lower, q, D
        lower = next_j


def mobius(d):
    value = 1
    m = d
    for p in range(2, isqrt(d)+1):
        if m%p == 0:
            m //= p
            if m%p == 0:
                return 0
            value = -value
    return -value if m>1 else value


@lru_cache(None)
def coefficients(d):
    phi = sum(gcd(i,d) == 1 for i in range(d))
    idx = (d**16).bit_length()-1
    mu = mobius(d)
    return 6931*idx//phi if mu == -1 else 0, 6932*(idx+1)//phi+1 if d != 1 and mu == 1 else 0


@lru_cache(None)
def coprime_basis(d):
    return sum(int(gcd(d,2*j) == 1) << (BITS*j) for j in range(d))


def score_word(L, N, D):
    word = 0
    total_debit = 0
    budget = 0
    word_mask = (1 << (BITS*N))-1
    ones = word_mask//(BASE-1)
    for d in range(1,D+1):
        gain, debit = coefficients(d)
        total_debit += debit
        budget += gain+debit
        if gain == debit == 0:
            continue
        off = L%d
        repeats = (off+N)//d+1
        repeated = ((1 << (BITS*d*repeats))-1)//((1 << (BITS*d))-1)
        mask = (coprime_basis(d)*repeated >> (BITS*off)) & word_mask
        word += gain*mask + debit*(ones-mask)
    T = SCALE+1+total_debit
    assert budget < HIGH and T <= HIGH
    assert (word+(HIGH-T)*ones) & (HIGH*ones) == HIGH*ones
    min_value, position = min((((word >> (BITS*i)) & (BASE-1))-total_debit,2*(L+i)) for i in range(N))
    return min_value, position


def table_module():
    rows = [(0, 0, 0)]+[(*coefficients(d), coprime_basis(d)) for d in range(1,180)]
    lines = ['import MainPeriodic', '', '/-! Reflected coefficients and coprimality bases through modulus 179. -/',
             'namespace OMA.GoldbachMainTerm', 'open Finset', '', 'set_option maxRecDepth 30000',
             'set_option maxHeartbeats 0', 'set_option Elab.async false', '',
             'private def weightRows : Array (ℕ × ℕ × ℕ) := #[']
    lines.extend(f'  ({x},{y},{hex(z)})'+(',' if d<179 else ']') for d,(x,y,z) in enumerate(rows))
    lines += ['', 'def tableRow (d : ℕ) := (weightRows[d]?).getD (0,0,0)', '']
    for d in range(180):
        lines.append(f'private theorem row{d} : tableRow {d} = (gain {d},debit {d},coprimeBasis (2^23) {d}) := by decide +kernel')
    lines += ['', 'theorem table_row_correct {d : ℕ} (hd : d≤179) :',
              '    tableRow d = (gain d,debit d,coprimeBasis (2^23) d) := by', '  interval_cases d']
    lines += [f'  · exact row{d}' for d in range(180)]
    lines += ['', 'end OMA.GoldbachMainTerm', '', '#print axioms OMA.GoldbachMainTerm.table_row_correct', '']
    return '\n'.join(lines)


def interval_tree(groups, name, indent='  '):
    if len(groups)==1:
        label, _, _ = groups[0]
        return [f'{indent}exact {name}{label} j (by omega) (by omega)']
    mid = len(groups)//2
    cut = groups[mid][1]
    lines = [f'{indent}by_cases h{cut} : j<{cut}']
    for subset in (groups[:mid],groups[mid:]):
        nested = interval_tree(subset, name, indent+'  ')
        nested[0] = indent+'· '+nested[0].lstrip()
        lines.extend(nested)
    return lines


def shard_module(group, name):
    lines = ['import MainLaneChecks', '', '/-! Kernel certificates for a consecutive family of even-input blocks. -/',
             'namespace OMA.GoldbachMainTerm', '', 'set_option maxRecDepth 30000',
             'set_option maxHeartbeats 0', 'set_option Elab.async false', '']
    groups = []
    for L,N,q,D in group:
        lines += [f'private theorem block{L} : ∀ j, {L}≤j → j<{L+N} → mainStatement (2*j) := by',
                  f'  apply table_block {L} {N} {q} {D} (by decide) (by decide +kernel) (by decide +kernel)',
                  '    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
                  '  decide +kernel', '']
        groups.append((L,L,L+N))
    lines += [f'theorem segment{name} : ∀ j, {groups[0][1]}≤j → j<{groups[-1][2]} → mainStatement (2*j) := by',
              '  intro j hlo hhi', *interval_tree(groups,'block'), '', 'end OMA.GoldbachMainTerm', '',
              f'#print axioms OMA.GoldbachMainTerm.segment{name}', '']
    return '\n'.join(lines)


def aggregate_module(groups):
    names = [f'{i:03d}' for i in range(len(groups))]
    lines = [f'import MainLaneSegment{name}' for name in names]
    lines += ['', '/-! Exact main-term estimate for all even integers between 50000 and one million. -/',
              'namespace OMA.GoldbachMainTerm', '',
              'theorem main_term_through_million {n : ℕ} (hn : 50000<n) (hN : n≤1000000) (he : Even n) :',
              '    mainStatement n := by', '  obtain ⟨j,hj⟩ := he',
              '  rw [show n=2*j by omega]', '  have hlo : 25001≤j := by omega',
              '  have hhi : j<500001 := by omega']
    limits = [(name, group[0][0],group[-1][0]+group[-1][1]) for name, group in zip(names, groups,strict=True)]
    lines.extend(interval_tree(limits,'segment'))
    lines += ['', 'end OMA.GoldbachMainTerm', '', '#print axioms OMA.GoldbachMainTerm.main_term_through_million', '']
    return '\n'.join(lines)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--audit',action='store_true',help='Recompute every coefficient, packed score and guard')
    ap.add_argument('--directory', type=Path, help='Emit the coefficient table, all segments, and the aggregate here')
    args = ap.parse_args()
    ws = list(runs())
    assert sum(n for _,n,_,_ in ws)==LAST-FIRST+1
    print(f'{len(ws)} blocks covering all {LAST-FIRST+1} even inputs.')
    if args.directory:
        out=args.directory
        out.mkdir(exist_ok=True,parents=True)
        groups=[ws[i:i+8] for i in range(0,len(ws),8)]
        (out/'MainLaneTable.lean').write_text(table_module())
        for i, group in enumerate(groups):
            name=f'{i:03d}'
            (out/f'MainLaneSegment{name}.lean').write_text(shard_module(group,name))
        (out/'MainTermMillion.lean').write_text(aggregate_module(groups))
    if args.audit:
        value,n = min(score_word(l,n,d) for l,n,_,d in ws)
        print(f'Minimum fixed-point lower bound {value}/{SCALE}, attained at n={n}.')


if __name__ == '__main__':
    main()
