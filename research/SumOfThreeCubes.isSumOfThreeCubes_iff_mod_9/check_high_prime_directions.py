"""Check the finite prime directions using exact integer arithmetic."""

from functools import cache
from itertools import product
from json import loads
from math import gcd, isqrt
from pathlib import Path


@cache
def is_prime(q):
    if q < 2 or q % 2 == 0:
        return q == 2
    return all(q % p for p in range(3, isqrt(q) + 1, 2))


def det2(a, b, c, d):
    return a * d - b * c


def archimedean_certificate(vectors, heights, ratio):
    rows = [[x * x for x in v] for v in vectors]
    row_cofactors = []
    for i in range(3):
        a, b = (rows[(i+t) % 3] for t in (1, 2))
        row_cofactors.append([
            det2(a[(j+1) % 3], a[(j+2) % 3], b[(j+1) % 3], b[(j+2) % 3])
            for j in range(3)])
    determinant = sum(x*y for x, y in zip(rows[0], row_cofactors[0]))
    inverse_norm = sum(h*h*sum(x*x for x in cofactor)
                       for h, cofactor in zip(heights, row_cofactors))
    return 36*inverse_norm < ratio*determinant**2


def local_mask(q, u, h, classes, squares):
    modulus = 243
    u, h, q = u % modulus, h % modulus, q % modulus
    mask = 0
    for i, (b, c) in enumerate(classes):
        m = 2*u - 3 + 3*b*(u-3)**2 + 9*c*h*h
        constant = (1-9*b)**2 + 3*b*(2-9*b)*u + 9*c*c*h
        if (m*m - 4*q*constant) % modulus in squares:
            mask |= 1 << i
    return mask


def check():
    data = loads(Path(__file__).with_name("high_prime_directions.json").read_text())
    directions = data["directions"]
    classes = [(b, c) for b, c in product(range(81), range(27))
               if (b + c**3) % 9 in (2, 3, 6, 7)]
    squares = {s*s % 243 for s in range(243)} - {0}
    vectors, heights, masks = [], [], []
    for q, u, h in directions:
        v = (u, 3-u, 3*h)
        assert q > 10**6 and is_prime(q) and sum(x**3 for x in v) == 9*q
        assert gcd(*v) == 1 and u % 3 != 0
        vectors.append(v)
        heights.append(max(map(abs, v)))
        masks.append(local_mask(q, u, h, classes, squares))
    groups = data["groups"]
    assert [group["height_ratio"] for group in groups] == [1000, 125, 125, 125, 125, 125]
    used = set()
    for index, group in enumerate(groups):
        ratio = group["height_ratio"]
        cover, primes = 0, set()
        for ids in group["triples"]:
            assert len(ids) == 3 and all(0 <= i < len(directions) for i in ids)
            assert all(heights[i] >= ratio*directions[i][0] for i in ids)
            distinct = {directions[i][0] for i in ids}
            assert len(distinct) == 3
            primes |= distinct
            assert archimedean_certificate([vectors[i] for i in ids],
                                           [heights[i] for i in ids], ratio)
            i, j, k = ids
            cover |= masks[i] & masks[j] & masks[k]
        assert cover == (1 << len(classes)) - 1
        if index > 0:
            assert used.isdisjoint(primes)
            used |= primes
        print(f"Group {index} covers {len(classes)} classes with {len(primes)} primes.")
    print(f"Verified {len(directions)} directions in six groups.")


if __name__ == "__main__":
    check()
