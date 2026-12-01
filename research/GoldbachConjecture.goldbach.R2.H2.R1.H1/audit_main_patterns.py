#!/usr/bin/env python3
"""Independently recompute the signed weights, column maxima, and integer cutoff coverage."""

import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path
import re


def sieve(limit):
    primes = []
    phi = list(range(limit+1))
    mu = [1]*(limit+1)
    divisors = [[] for _ in range(limit+1)]
    for p in range(2, limit+1):
        if divisors[p]:
            continue
        primes.append(p)
        for n in range(p, limit+1, p):
            divisors[n].append(p)
            phi[n] = phi[n]//p*(p-1)
            mu[n] = -mu[n]
        for n in range(p*p, limit+1, p*p):
            mu[n] = 0
    weights = [0]*(limit+1)
    for n in range(2, limit+1):
        index = (n**16).bit_length()-1
        weights[n] = (6931*index//phi[n] if mu[n] == -1 else
                      -(6932*(index+1)//phi[n]+1) if mu[n] == 1 else 0)
    return primes, divisors, weights


def cutoff_extrema():
    spans = []
    for q in range(1, 101):
        lo = max(50002, q**4)
        hi = min(100000000, (q+1)**4-1)
        lo += lo%2
        hi -= hi%2
        if lo <= hi:
            spans.append((isqrt(lo//q), lo))
            spans.append((isqrt(hi//q), hi))
    return min(spans), max(spans)


def audit(source):
    pattern = re.compile(r'theorem patternGuard\d+_\d+ : RegionOK (\d+) (\d+) (\d+) (\d+) (\d+) :=')
    guards = {}
    for file in sorted(source.glob('MainPatternGuards*.lean')):
        for L,U,b,k,M in pattern.findall(file.read_text()):
            L,U,b,k,M = map(int,(L,U,b,k,M))
            assert (L,U,b) not in guards
            guards[L,U,b] = (k,M)
    assert guards, 'Pass a directory produced by generate_main_patterns.py.'
    bands = sorted({(L,U) for L,U,_ in guards})
    assert all(bands[i][0] == bands[i-1][1]+1 for i in range(1,len(bands)))
    minimum,maximum = cutoff_extrema()
    assert bands[0][0] <= minimum[0] and maximum[0] <= bands[-1][1]
    primes, divisors, weights = sieve(bands[-1][1])
    masks = [b for b in range(2,30031,2) if 30030%b == 0]
    assert set(guards) == {(L,U,b) for L,U in bands for b in masks}
    margin_cases = []
    for (L,U,b),(k,M) in sorted(guards.items()):
        assert (U+1)**8 <= (b*17*19**k)**3 or 100000000 < b*17*19**k
        values = [0]+[min(weights[j],0) if j>L else weights[j] for j in range(1,U+1)]
        for j in range(1,U+1):
            if gcd(b,j) != 1:
                values[j] = 0
        original = sum(values)
        columns = [0]
        for p in primes:
            if p<17 or p>U:
                continue
            total = 0
            for j in range(p,U+1,p):
                if values[j] < 0 and any(17 <= q < p for q in divisors[j]):
                    continue
                total += values[j]
            columns.append(total)
        assert max(columns) == M,(L,U,b,M,max(columns))
        margin = original-k*M-160000
        assert margin > 0,(L,U,b,margin)
        margin_cases.append((margin,L,U,b,k,M,original))
    sample = []
    for n in sorted({50002, minimum[1], maximum[1], 1000000, 99999998, 100000000}):
        q = isqrt(isqrt(n))
        D = isqrt(n//q)
        direct = sum(weights[d] for d in range(1,D+1) if gcd(n,d) == 1)
        assert direct>160000
        sample.append(dict(n=n,cutoff=D,fixed_point_lower_numerator=direct))
    margin,L,U,b,k,M,base = min(margin_cases)
    return dict(input_interval=[50002,100000000],number_of_even_inputs=49975000,
                scale=160000,min_attained_cutoff=minimum[0],max_attained_cutoff=maximum[0],
                cutoff_bands=len(bands),gcd_masks=len(masks),verified_guards=len(guards),
                minimum_integer_margin=dict(margin=margin,cutoff_low=L,cutoff_high=U,
                                            small_prime_part=b,unrepresented_primes_cap=k,
                                            single_prime_loss_cap=M,base=base),
                direct_checks=sample)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source_directory',type=Path)
    parser.add_argument('--json',type=Path)
    args=parser.parse_args()
    report=json.dumps(audit(args.source_directory),indent=2)+'\n'
    if args.json:
        args.json.write_text(report)
    else:
        print(report,end='')
