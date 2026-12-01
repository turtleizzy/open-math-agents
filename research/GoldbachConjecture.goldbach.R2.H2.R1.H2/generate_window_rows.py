#!/usr/bin/env python3
"""Emit shared endpoint tables for the first 500 even inputs. Lean checks the tables."""
from argparse import ArgumentParser
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
WINDOWS = ((50002, 50502), (50502, 51000))
ENDS = sorted({x - 2 for pair in WINDOWS for x in pair})
LIMIT = max(ENDS)
BASE = 2097152
SCALE = 160000
RADIX_BITS = 52

def primes_through(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return [p for p, v in enumerate(flags) if v]

def index(p):
    return (p**16).bit_length() - 1

def log_hi(p):
    return 6932 * (index(p) + 1)

def cutoff(n):
    return isqrt(n // isqrt(isqrt(n)))

MODULI = [d for d in range(3, 1 + max(cutoff(n) for n in range(50002, 51001, 2)), 2)
          if all(d % (i*i) != 0 for i in range(2, isqrt(d) + 1))]
PRIMES = primes_through(LIMIT)

def rows_for(endpoint):
    tags = [(p, index(p)*BASE+1) for p in PRIMES if p <= endpoint]
    result = {}
    for d in MODULI:
        digits = [0] * d
        for p, t in tags:
            digits[p%d] += t
        assert all(v < 1 << RADIX_BITS for v in digits)
        result[d] = digits
    return result

def pack(digits):
    return sum(x << (i*RADIX_BITS) for i, x in enumerate(digits))

def numerals(values):
    return ','.join(map(str, values))

def generate_range_certificate(output_dir):
    code = ['import WindowArithmetic', '',
            '/-! Reflected arithmetic for the 500 even inputs in the two endpoint windows.',
            'Regenerate with `generate_window_rows.py`. -/', '', 'namespace GoldbachFinite',
            'open Finset', 'set_option maxHeartbeats 0', 'set_option maxRecDepth 20000',
            'set_option Elab.async false', '']
    for lo, hi in WINDOWS:
        for d in MODULI:
            code.extend([f'private theorem row{lo}_{d} : onRange (rowCheck {lo} {hi} {d}) 0 {d} :=',
                         '  by decide +kernel'])
        code += ['', f'private theorem capsOK{lo} : ∀ d ∈ windowModuli, ∀ a < d, rowCheck {lo} {hi} d a := by',
                 '  intro d hd a ha', '  simp only [windowModuli,mem_insert,mem_singleton] at hd',
                 '  rcases hd with '+' | '.join('rfl' for _ in MODULI)]
        for d in MODULI:
            code.append(f'  · exact onRange_of_mem row{lo}_{d} (Nat.zero_le _) ha')
        code.append('')
        count = (hi-lo)//2 + 1
        blocks = list(range(0, count, 16))
        for i in blocks:
            length = min(16, count-i)
            code.extend([f'private theorem budget{lo}_{i} : onRange (budgetCheck {lo}) {i} {length} :=',
                         '  by decide +kernel'])
        code.extend(['',f'private theorem budgets{lo} {{i : ℕ}} (hi : i < {count}) : budgetCheck {lo} i := by'])
        for i in blocks[:-1]:
            code += [f'  by_cases h{i} : i < {i+16}',
                     f'  · exact onRange_of_mem budget{lo}_{i} (by omega) (by omega)']
        i = blocks[-1]
        code += [f'  exact onRange_of_mem budget{lo}_{i} (by omega) (by omega)', '',
                 f'private theorem range{lo} (hr : EndpointRowIdentity) {{n : ℕ}}',
                 f'    (hn : {lo} ≤ n) (hN : n ≤ {hi}) (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by',
                 f'  apply checked_window (L:={lo}) (U:={hi}) (by decide) (by decide) hn hN he',
                 f'    (by decide +kernel) (by decide +kernel) hr capsOK{lo}',
                 '  obtain ⟨v,hv⟩ := he',
                 f'  let i := (n-{lo})/2',
                 f'  have hin : i < {count} := by dsimp [i]; omega',
                 f'  have hnval : {lo}+2*i = n := by dsimp [i]; omega',
                 f'  rw [← hnval]', f'  exact of_decide_eq_true (budgets{lo} hin)', '']
    code += ['/-- Universal finite estimate from the checked arithmetic and the 72 histogram identities. -/',
             'theorem window_range_51000 (hr : EndpointRowIdentity) {n : ℕ}',
             '    (hn : 50000 < n) (hN : n ≤ 51000) (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by',
             '  by_cases h : n ≤ 50502', '  · apply range50002 hr _ h he',
             '    obtain ⟨v,hv⟩ := he', '    omega', '  · exact range50502 hr (by omega) hN he', '',
             'end GoldbachFinite', '', '#print axioms GoldbachFinite.window_range_51000', '']
    (output_dir/'WindowRange51000.lean').write_text('\n'.join(code))


def main(output_dir):
    output_dir.mkdir(exist_ok=True, parents=True)
    tables = {p: rows_for(p) for p in ENDS}
    # This independently tests the intended thresholds before emitting the data.
    caps = {}
    for lo, hi in WINDOWS:
        caps[lo] = {}
        weighted_caps = {}
        for d in MODULI:
            phi = sum(gcd(a, d) == 1 for a in range(d))
            weighted_caps[d] = []
            caps[lo][d] = []
            for a, z in zip(tables[lo-2][d], tables[hi-2][d]):
                lower = (hi*SCALE+phi-1)//phi + log_hi(hi) - 6931*(a//BASE)
                upper = 6932*(z//BASE+z%BASE) - (lo*SCALE//phi)
                m = max(0, lower, upper)
                weighted_caps[d].append(log_hi(d) * m)
                caps[lo][d].append(m)
        ratios = []
        for n in range(lo, hi+1, 2):
            total = sum(weighted_caps[d][n%d] for d in MODULI if gcd(d,n)==1)
            assert 5*total <= n*SCALE**2
            ratios.append((5*total/(n*SCALE**2), n))
        ratio, n = max(ratios)
        print(f"{lo} through {hi}: largest upper bound relative to the budget {ratio:.9f} at n={n}")

    code = ['import FiniteWindow', '', '/-! Numeric endpoint tables. Regenerate with `generate_window_rows.py`. -/',
            'namespace GoldbachFinite', '',
            'def windowEnds : Finset ℕ := {' + numerals(ENDS) + '}',
            'def windowModuli : Finset ℕ := {' + numerals(MODULI) + '}', '']
    for p in ENDS:
        code.append(f'private def endpointRows{p} : Array ℕ := #[')
        code.extend(('  '+hex(pack(tables[p].get(d, [])))+(',' if d<MODULI[-1] else ']'))
                    for d in range(MODULI[-1]+1))
        code.append('')
    code += ['def rowCode (P d : ℕ) : ℕ :=']
    for p in ENDS:
        code.append(f'  if P = {p} then endpointRows{p}[d]?.getD 0 else')
    code.extend(['  0', ''])
    for lo, _hi in WINDOWS:
        code.append(f'private def caps{lo} : Array (Array ℕ) := #[')
        code.extend('  #['+numerals(caps[lo].get(d, []))+']'+(',' if d<MODULI[-1] else ']')
                    for d in range(MODULI[-1]+1))
        code.append('')
    code.extend(['def windowCaps (L d a : ℕ) : ℕ :=',
                 '  let caps := if L = 50002 then caps50002 else caps50502',
                 '  ((caps[d]?).getD #[])[a]?.getD 0',
                 '', 'end GoldbachFinite', ''])
    (output_dir/'WindowRows.lean').write_text('\n'.join(code))
    generate_range_certificate(output_dir)

if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directory', type=Path, default=HERE)
    main(parser.parse_args().directory)
