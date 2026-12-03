"""Replay the finite Brauer-evaluation calculations with integer arithmetic."""
from math import isqrt


def finite_rows():
    rows = {
        5: (3, 3), 7: (3, 2), 11: (3, 3), 13: (2, 1), 17: (2, 2),
        19: (4, 1), 23: (7, 17), 29: (10, 10), 31: (6, 13), 37: (6, 18),
        41: (8, 8), 43: (4, 4), 47: (11, 29), 53: (2, 18), 59: (3, 17),
        61: (23, 6), 67: (1, 14), 71: (21, 47), 73: (36, 8), 79: (24, 53),
    }
    primes = [p for p in range(5, 83) if all(p % d for d in range(2, isqrt(p) + 1))]
    assert list(rows) == primes
    for p, (a, b) in rows.items():
        c = 2 * a - b
        assert (2 * a * b * c + 1) % p == 0
        expected = p - 1 if p in {7, 13} else 1
        assert pow(a * b, (p - 1) // 2, p) == expected
        assert pow(a * c, (p - 1) // 2, p) == expected
    for p in (7, 13):
        for a in range(p):
            for b in range(p):
                c = 2 * a - b
                if (2 * a * b * c + 1) % p == 0:
                    assert pow(a * b, (p - 1) // 2, p) == p - 1
                    assert pow(a * c, (p - 1) // 2, p) == p - 1


def dyadic_part(z):
    assert z != 0
    exponent = (z & -z).bit_length() - 1
    return exponent, z >> exponent


def quaternion_at_two(x, y):
    a, u = dyadic_part(x)
    b, v = dyadic_part(y)
    return (((u - 1) // 2) * ((v - 1) // 2)
            + a * ((v * v - 1) // 8) + b * ((u * u - 1) // 8)) % 2


def dyadic_rows():
    rows = [
        ((-3, -1, -1, 0), (-21, -1, -2, 1)),
        ((-10, -2, -1, 0), (-78, -2, -1, -2)),
        ((-316, -2, -1, -3), (-28, -2, 1, -1)),
    ]
    for exponent, row in enumerate(rows):
        for expected, (n, m, u, k) in enumerate(row):
            t = m * k
            a2, b, c = 2 * u + t, u - t, u + 2 * t
            assert n == m**3 + a2 * b * c
            assert dyadic_part(n)[0] == exponent
            assert quaternion_at_two(n * m, 2 * a2 * b) == expected
            assert quaternion_at_two(n * m, 2 * a2 * c) == expected


if __name__ == "__main__":
    finite_rows()
    dyadic_rows()
    print("Verified 20 finite-field rows, both exceptional fields, and all six dyadic rows.")
