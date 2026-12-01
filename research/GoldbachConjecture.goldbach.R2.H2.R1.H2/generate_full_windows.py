#!/usr/bin/env python3
"""Generate packed row tables and Lean budget certificates for the full finite range."""
from argparse import ArgumentParser
import json
from math import gcd, isqrt
from pathlib import Path

from generate_window_rows import BASE, SCALE, RADIX_BITS, index, log_hi, primes_through

ROOT = Path(__file__).resolve().parent
CHUNK = 16


def balanced_windows(manifest):
    shards = manifest['shards']
    last = manifest['lower']
    for shard in shards:
        for w in shard['windows']:
            assert w['L'] == last and w['L'] % 2 == w['U'] % 2 == 0 and w['U'] > last
            last = w['U']
    assert last == manifest['upper']
    return shards


def modulus_set(L, U):
    cutoff = isqrt(U // isqrt(isqrt(L)))
    return [d for d in range(3, cutoff+1, 2) if all(d%(t*t) for t in range(2, isqrt(d)+1))]


def lean_set(numbers):
    return '{' + ','.join(map(str, numbers)) + '}'


def lean_array(numbers):
    return '#[' + ','.join(map(str, numbers)) + ']'


def packed(digits):
    return sum(v << (RADIX_BITS*i) for i, v in enumerate(digits))


def calculate_tables(shards):
    selected_ends = sorted({p for shard in shards for p in shard['endpoints']})
    all_moduli = sorted({d for shard in shards for d in shard['moduli']})
    rows = {d: [0]*d for d in all_moduli}
    final_endpoint = max(selected_ends)
    primes = iter((p, index(p)*BASE+1) for p in primes_through(final_endpoint))
    p, tag = next(primes)
    for endpoint in selected_ends:
        while p <= endpoint:
            for d, bins in rows.items():
                bins[p % d] += tag
            p, tag = next(primes, (final_endpoint+1, 0))
        yield endpoint, {d: tuple(bins) for d, bins in rows.items()}


def row_caps(w, d, lower, upper):
    L, U, B = w['L'], w['U'], w['B']
    phi = sum(gcd(a, d) == 1 for a in range(d))
    g = gcd(d, B)
    caps = [0]*g
    for a, (lo, hi) in enumerate(zip(lower, upper, strict=True)):
        if gcd(a, d) != 1:
            continue
        lower_error = (U*SCALE+phi-1)//phi + log_hi(U) - 6931*(lo//BASE)
        upper_error = 6932*(hi//BASE+hi%BASE) - L*SCALE//phi
        caps[a%g] = max(caps[a%g], lower_error, upper_error)
    return caps


def data_module(sh, tables):
    name = sh['name']
    lines = ['import FullWindowVerification', '',
             '/-! Packed endpoint rows and integer caps for a shard of the finite Goldbach calculation. -/',
             f'namespace GoldbachFinite.Shard{name}', 'open Finset', '',
             'def endpoints : Finset ℕ := '+lean_set(sh['endpoints']),
             'def moduli : Finset ℕ := '+lean_set(sh['moduli']), '']
    for p in sh['endpoints']:
        lines.append(f'private def endpoint{p} : Array ℕ := #[')
        lines.extend('  '+hex(packed(tables[p][d]) if d in sh['moduli'] else 0)+
                     (',' if d<sh['moduli'][-1] else ']')
                     for d in range(sh['moduli'][-1]+1))
    lines += ['', 'def rowCode (P d : ℕ) : ℕ :=']
    lines += [f'  if P = {p} then endpoint{p}[d]?.getD 0 else' for p in sh['endpoints']]
    lines += ['  0', '', 'def RowsCorrect : Prop :=',
              '  ∀ P ∈ endpoints, ∀ d ∈ moduli, ∀ a < d,',
              '    histSum P d a = (rowCode P d % radix^(a+1))/radix^a', '']
    for i, w in enumerate(sh['windows']):
        L, U, B = w['L'], w['U'], w['B']
        ds = modulus_set(L, U)
        caps = {d: row_caps(w, d, tables[L-2][d], tables[U-2][d]) for d in ds}
        representatives = range(L, U+1, 2) if B == 0 else range(B)
        for r in representatives:
            used = sum(log_hi(d)*caps[d][r % len(caps[d])] for d in ds)
            if 5*used > L*SCALE**2:
                raise ValueError(f'failed budget for {L}, {U}, B={B}, r={r}')
        lines += [f'private def caps{i} : Array (Array ℕ) := #[']
        lines.extend('  '+lean_array(caps.get(d, []))+(',' if d<ds[-1] else ']')
                     for d in range(ds[-1]+1))
        lines += [f'def win{i} : FullWindow where', f'  L := {L}', f'  U := {U}',f'  B := {B}',
                  '  moduli := '+lean_set(ds), f'  caps := caps{i}', '']
    lines += [f'end GoldbachFinite.Shard{name}', '']
    return '\n'.join(lines)


def cert_module(sh):
    name = sh['name']
    lines = [f'import FullWindowData{name}', '',
             '/-! Kernel-checked residue bounds and budgets for each window of this shard. -/',
             f'namespace GoldbachFinite.Shard{name}', 'open Finset', '',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 20000', 'set_option Elab.async false', '']
    for i, w in enumerate(sh['windows']):
        L, U, B = w['L'], w['U'], w['B']
        ds = modulus_set(L, U)
        # Separate the expensive closed checks so the kernel can discard their temporary data.
        lines += [f'private theorem rows{i}_{d} : onRange (win{i}.rowTest rowCode {d}) 0 {d} := by decide +kernel'
                  for d in ds]
        lines += [f'private theorem rows{i} : ∀ d ∈ win{i}.moduli, onRange (win{i}.rowTest rowCode d) 0 d := by',
                  '  intro d hd',f'  change d ∈ ({lean_set(ds)} : Finset ℕ) at hd',
                  '  simp only [mem_insert,mem_singleton] at hd',
                  '  rcases hd with '+' | '.join('rfl' for _ in ds)]
        lines += [f'  · exact rows{i}_{d}' for d in ds]
        count = (U-L)//2+1 if B == 0 else B
        chunks = list(range(0, count, CHUNK))
        lines += [f'private theorem budgets{i}_{k} : onRange win{i}.budgetTest {k} {min(CHUNK, count-k)} := by decide +kernel'
                  for k in chunks]
        lines += [f'private theorem budgets{i} (a : ℕ) (ha : a<win{i}.numCases) : win{i}.budgetTest a := by',
                  f'  have hc : win{i}.numCases = {count} := by decide +kernel', '  rw [hc] at ha']
        for k in chunks[:-1]:
            lines += [f'  by_cases h{k} : a<{k+CHUNK}',
                      f'  · exact onRange_of_mem budgets{i}_{k} (by omega) (by omega)']
        lines += [f'  exact onRange_of_mem budgets{i}_{chunks[-1]} (by omega) (by omega)', '',
                  f'private theorem verified{i} (hr : RowsCorrect) {{n : ℕ}} (hl : {L}≤n) (hu : n≤{U})',
                  '    (he : Even n) : filteredWeight n ≤ (1/5:ℝ)*n := by',
                  f'  have hsub : win{i}.moduli ⊆ moduli := by decide +kernel',
                  f'  exact fullWindow_of_checks win{i} rowCode (by decide +kernel) (by decide +kernel)',
                  '    (by decide +kernel) (by decide +kernel)',
                  '    (fun d hd => hr _ (by decide +kernel) d (hsub hd))',
                  f'    (fun d hd => hr _ (by decide +kernel) d (hsub hd)) rows{i} budgets{i} hl hu he', '']
    lines += ['theorem range_of_rows (hr : RowsCorrect) {n : ℕ}',
              f'    (hl : {sh["windows"][0]["L"]} ≤ n) (hu : n ≤ {sh["windows"][-1]["U"]}) (he : Even n) :',
              '    filteredWeight n ≤ (1/5:ℝ)*n := by']
    for i, w in enumerate(sh['windows'][:-1]):
        lines += [f'  by_cases h{i} : n≤{w["U"]}',f'  · exact verified{i} hr (by omega) h{i} he']
    lines += [f'  exact verified{len(sh["windows"])-1} hr (by omega) hu he','',
              f'end GoldbachFinite.Shard{name}', '', f'#print axioms GoldbachFinite.Shard{name}.range_of_rows', '']
    return '\n'.join(lines)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--shard', action='append', help='Generate only the named three-digit shard.')
    parser.add_argument('--directory', type=Path, default=ROOT/'full')
    args = parser.parse_args()
    selected = set(args.shard or [])
    all_shards = balanced_windows(json.loads((ROOT/'full/windows.json').read_text()))
    shards = [s for s in all_shards if not selected or s['name'] in selected]
    if selected != set() and len(shards) != len(selected):
        raise ValueError('Unknown shard name')
    args.directory.mkdir(exist_ok=True, parents=True)
    stream = iter(calculate_tables(shards))
    previous, table = -1, None
    for sh in shards:
        tables = {}
        for endpoint in sh['endpoints']:
            if endpoint != previous:
                previous, table = next(stream)
            assert previous == endpoint
            tables[endpoint] = table
        (args.directory/f'FullWindowData{sh["name"]}.lean').write_text(data_module(sh, tables))
        (args.directory/f'FullWindowChecks{sh["name"]}.lean').write_text(cert_module(sh))
        print(f'Generated shard {sh["name"]}', flush=True)


if __name__ == '__main__':
    main()
