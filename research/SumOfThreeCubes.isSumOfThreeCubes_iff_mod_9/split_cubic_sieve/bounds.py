"""Check height ranges from the necessary cubic-family residue rows."""
from functools import lru_cache
from math import gcd
from pathlib import Path
import json

ROWS = {int(p): values for p, values in
        json.loads((Path(__file__).resolve().parent/'rows.json').read_text()).items()}
NO_POSITIVE_A = {37, 67, 73}
OTHER_PRIMES = (37,73,43,67,109,97,31,79,127,103,139)
MIXED = {p:{a for a,b,c in rows if b} for p, rows in ROWS.items()}


def valuation(x, p):
    assert x
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def integer_centers(bound):
    allowed = {p:{c for a,b,c in rows} for p, rows in ROWS.items()}
    primes = sorted(allowed, key=lambda p: len(allowed[p])/p)
    mod, crowd = 1, [0]
    while primes and mod <= 2*bound:
        p = primes.pop(0)
        inverse = pow(mod, -1, p)
        crowd = [r+mod*((a-r)*inverse % p) for r in crowd for a in allowed[p]]
        mod *= p
        crowd = [r for r in crowd if min(r, mod-r) <= bound]
    assert mod > 2*bound
    signed = [r if r <= bound else r-mod for r in crowd]
    return sorted((r for r in signed if r%19 and
                   all(r%p in allowed[p] for p in primes)), key=abs)


@lru_cache(None)
def ratio_classes(primes, invert):
    mod, classes = 1, [0]
    for p in primes:
        if invert:
            allowed = {0} | {pow(a,-1,p) for a in MIXED[p]}
        else:
            allowed = MIXED[p] | ({0} if p not in NO_POSITIVE_A else set())
        inv = pow(mod, -1, p)
        classes = [r+mod*((s-r)*inv % p) for r in classes for s in allowed]
        mod *= p
    return mod, classes


def allowed_fraction(a, b):
    if not a or gcd(a,b) != 1 or b%19 or valuation(b,19)%3 == 0:
        return False
    for p in ROWS:
        if a%p == 0:
            if p in NO_POSITIVE_A or valuation(a,p)%4:
                return False
        elif b%p == 0:
            if valuation(b,p)%3:
                return False
        elif a*pow(b,-1,p)%p not in MIXED[p]:
            return False
    return True


def leading_coefficients(bound):
    result = set()
    for da, db in [(1,19*7**3*13**3), (7**4*13**4,19),
                   (7**4,19*13**3), (13**4,19*7**3)]:
        ja, jb = bound//da, bound//db
        if not ja or not jb:
            continue
        invert = (2*ja < jb)
        outer = ((da*j for j in range(-ja,ja+1) if j) if invert else
                 (db*j for j in range(1,jb+1)))
        stride, inner_bound = (db,jb) if invert else (da,ja)
        for v in outer:
            if gcd(v,stride) != 1:
                continue
            if invert:
                if any(v%p == 0 and (p in NO_POSITIVE_A or valuation(v,p)%4)
                       for p in OTHER_PRIMES):
                    continue
            elif valuation(v,19)%3 == 0 or any(v%p == 0 and valuation(v,p)%3
                                                for p in OTHER_PRIMES):
                continue
            primes, mod = [], 1
            for p in OTHER_PRIMES:
                if v % p == 0:
                    continue
                primes.append(p)
                mod *= p
                if mod > 2*inner_bound:
                    break
            assert mod > 2*inner_bound
            _, classes = ratio_classes(tuple(primes), invert)
            scale = v*pow(stride, -1, mod)%mod
            for r in classes:
                j = scale*r%mod
                if j > inner_bound:
                    j -= mod
                if not j or abs(j)>inner_bound or (invert and j<0):
                    continue
                a,b = (v,stride*j) if invert else (stride*j,v)
                if allowed_fraction(a,b):
                    result.add((a,b))
    return sorted(result, key=lambda pair: (max(abs(pair[0]),pair[1]), pair))


if __name__ == '__main__':
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('type',choices=['center','leading'])
    parser.add_argument('bound',type=int)
    args=parser.parse_args()
    fn=integer_centers if args.type=='center' else leading_coefficients
    result=fn(args.bound)
    print(len(result),result[:35])
