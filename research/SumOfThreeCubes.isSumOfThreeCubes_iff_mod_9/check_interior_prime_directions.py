"""Exact finite prime directions in the interior q² between H³ and 4H³."""

from itertools import product
from json import loads
from math import gcd, isqrt, prod
from pathlib import Path

from check_high_prime_directions import local_mask
from check_high_prime_source_bound import verify_source_bound


def prime_divisors_for_check(limit):
    sieved = bytearray([1]) * (limit+1)
    sieved[:2] = bytes(2)
    for n in range(2, isqrt(limit)+1):
        if sieved[n]:
            sieved[n*n::n] = bytes((limit-n*n)//n+1)
    return [p for p in range(2, limit+1) if sieved[p]]


def positive_sum(vectors, primes):
    heights = [max(map(abs, v)) for v in vectors]
    common_scale = prod(h*h for h in heights)
    matrix = [[0]*3 for _ in range(3)]
    for (x, y, z), H, q in zip(vectors, heights, primes):
        b = (x*x+y*y, x*x-y*y, z*z)
        a = ((3, x-y, 0), (x-y, 3, 0), (0, 0, z))
        scale = common_scale//(H*H)
        for i, j in product(range(3), repeat=2):
            matrix[i][j] += scale*(b[i]*b[j]-12*q*a[i][j])
    (a, b, c), (_, d, e), (_, _, f) = matrix
    determinant = a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b
    return a > 0 and a*d-b*b > 0 and determinant > 0


def check():
    data = loads(Path(__file__).with_name("interior_prime_directions.json").read_text())
    directions, groups = data["directions"], data["groups"]
    assert len(groups) == 4
    divisors = prime_divisors_for_check(isqrt(max(q for q, _, _ in directions)))
    classes = [(b, c) for b, c in product(range(81), range(27))
               if (b+c**3) % 9 in (2, 3, 6, 7)]
    squares = {y*y % 243 for y in range(243)} - {0}
    masks, vectors = [], []
    for q, u, h in directions:
        assert q > 10**6
        for p in divisors:
            if p*p > q:
                break
            assert q % p
        v = (u, 3-u, 3*h)
        H = max(map(abs, v))
        assert gcd(*v) == 1 and u % 3 and sum(x**3 for x in v) == 9*q
        assert H**3 <= q*q <= 4*H**3
        masks.append(local_mask(q, u, h, classes, squares))
        vectors.append(v)
    used = set()
    for k, group in enumerate(groups):
        cover, primes = 0, set()
        for ids in group["triples"]:
            assert len(ids) == 3 and all(0 <= i < len(directions) for i in ids)
            qs = [directions[i][0] for i in ids]
            assert len(set(qs)) == 3
            primes.update(qs)
            assert positive_sum([vectors[i] for i in ids], qs)
            i, j, l = ids
            cover |= masks[i] & masks[j] & masks[l]
        assert cover == (1 << len(classes))-1 and used.isdisjoint(primes)
        used.update(primes)
        print(f"Interior group {k} covers {len(classes)} classes with {len(primes)} primes.")
    verify_source_bound(directions, groups, 10**10)


if __name__ == "__main__":
    check()
