"""Recheck all finite sign sets used for the fixed prime-coordinate fibers."""
from math import isqrt

from mixed_resolvent_brauer_check import dyadic_part, quaternion_at_two


def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p) + 1))


def odd_prime_images():
    for p in range(5, 83):
        if not prime(p):
            continue
        signatures = set()
        for a in range(1, p):
            for b in range(1, p):
                c = 2 * a - b
                if (2 * a * b * c + 1) % p == 0:
                    bits = tuple(int(pow(a * z, (p - 1) // 2, p) != 1) for z in (b, c))
                    signatures.add(bits)
        expected = {(0, 0), (0, 1), (1, 0), (1, 1)}
        if p == 5:
            expected.remove((1, 1))
        if p in (7, 13):
            expected = {(1, 1)}
        assert signatures == expected, (p, signatures)


def dyadic_rows():
    def image(first, depth, pairs):
        values = set()
        for b, c in pairs:
            assert dyadic_part(b * c * (b + c))[0] == depth
            values.add(tuple(quaternion_at_two(first, 2 * (b + c) * z) for z in (b, c)))
        return values

    full = {(0, 0), (0, 1), (1, 0), (1, 1)}
    diag = {(0, 0), (1, 1)}
    assert image(3, 1, [(1, 1), (1, 2), (2, 1), (1, 5)]) == full
    assert image(7, 1, [(1, 1), (2, 3), (1, 6), (1, 2)]) == full
    for w in (1, 3, 5, 7):
        assert image(4 * w, 1, [(1, 1), (1, 5)]) == (diag if w % 4 == 3 else {(0, 0)})
        if w % 4 == 3:
            assert image(8 * w, 2, [(1, 3), (1, 19)]) == diag
        else:
            assert image(8 * w, 2, [(1, 3), (3, 1)]) == full - diag


def examples():
    n = 21
    assert n == 16**3 - 14**3 - 11**3
    for q, depth in ((29, 1), (59, 3)):
        d = n + q**3
        assert prime(q) and q % 3 == 2 and q > abs(n)
        assert d % 7 not in (0, 3, 4)
        assert dyadic_part(d)[0] == depth
    assert n + 29**3 == 10 * 2441 and prime(2441)
    assert n + 59**3 == 205400
    assert [u for u in range(29) if (2*u**3 - 21) % 29 == 0] == [20]
    assert pow(2*20, 4, 29) == 25
    assert {pow(d, 4, 29) for d in range(1, 24411) if 24410 % d == 0} == {1, 7, 16, 24}


if __name__ == "__main__":
    odd_prime_images()
    dyadic_rows()
    examples()
    print("Verified all small-prime images, dyadic signature witnesses and examples.")
