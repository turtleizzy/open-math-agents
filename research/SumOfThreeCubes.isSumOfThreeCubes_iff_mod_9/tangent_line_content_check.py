"""Exhaust the projective direction classes at small prime powers for integral centers."""

from itertools import combinations, product
from math import gcd


def valuation(x, p, cap):
    for i in range(cap):
        if x % p:
            return i
        x //= p
    return cap


def local_directions(point, n, p, e):
    modulus = p**e
    gradient = [a*a for a in point[:3]] + [-n*point[3]**2]
    j, k = next(
        (j, k) for j in range(4) for k in range(4)
        if j != k and point[j] % p and gradient[k] % p
    )
    i, l = [v for v in range(4) if v not in (j, k)]
    for u, v in [(1, t) for t in range(modulus)] + [(p*t, 1) for t in range(modulus//p)]:
        direction = [0]*4
        direction[i] = u
        direction[l] = v
        direction[k] = -(gradient[i]*u + gradient[l]*v) * pow(gradient[k], -1, modulus) % modulus
        yield direction


def test_center(point, n, p, e):
    a, b, c, d = point
    numerators = point[:3]
    mod = p**e
    cubes = [x**3 for x in numerators]
    pair = [sum(cubes)-x for x in cubes]
    observed = []
    for v in local_directions(point, n, p, e):
        f = sum(x**3 for x in v[:3]) - n*v[3]**3
        h = sum(x*y*y for x, y in zip(numerators, v)) - n*d*v[3]**2
        observed.append(min(valuation(f, p, e), valuation(3*h, p, e)))
        if (3*n*a*b*c*d) % p:
            w = [d*x-v[3]*y for x, y in zip(v, numerators)]
            predicted = min(e, sum(min(valuation(x, p, e), valuation(y, p, e)) for x, y in zip(w, pair)))
            assert observed[-1] == predicted, (point, n, p, v, observed[-1], predicted)
        if n % p == 0 and (3*a*b*c*d) % p:
            ratios = [(d*x-v[3]*y)*pow(y, -1, mod) % mod for x, y in zip(v, numerators)]
            hdist = min(valuation(x-y, p, e) for x, y in combinations(ratios, 2))
            predicted = min(valuation(n, p, e), 2*hdist)
            assert observed[-1] == predicted, (point, n, p, v, observed[-1], predicted)
    fixed = int((p == 2 and all(x % 2 for x in (*point, n))) or (p == 3 and all(x % 3 for x in numerators)))
    assert min(observed) == fixed, (point, n, p, fixed, min(observed))
    if (3*n) % p and all(pair):
        bound = 0
        if any((t**3-n) % p == 0 for t in range(p)):
            for i, m in enumerate(pair):
                j, k = (i+1) % 3, (i+2) % 3
                den = gcd(numerators[j], numerators[k])**2 * gcd(numerators[i], d)**2
                assert m % den == 0
                bound = max(bound, valuation(m//den, p, e))
        assert max(observed) == bound, (point, p, max(observed), bound)
    return len(observed)


def main():
    centers = directions = 0
    for a, b, c in product(range(-5, 6), repeat=3):
        if not a <= b <= c or gcd(a, b, c) != 1:
            continue
        for d in range(1, 5):
            total = a**3+b**3+c**3
            if not total or total % d**3:
                continue
            n = total//d**3
            centers += 1
            for p, e in [(2, 4), (3, 3), (5, 2), (7, 2), (13, 2)]:
                directions += test_center((a, b, c, d), n, p, e)
    print(f"Verified {centers} centers and {directions} projective prime-power direction classes.")


if __name__ == "__main__":
    main()
