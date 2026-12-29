"""Finite check for nonzero classes in the homogeneous Davenport family."""
from math import gcd


def primes_below(n):
    sieve = bytearray([1]) * n
    for p in range(2, n):
        if sieve[p]:
            yield p
            sieve[p * p :: p] = bytearray(len(sieve[p * p :: p]))


def missed_classes(p):
    count = gcd(75, p - 1)
    exponent = (p - 1) // count
    found = set()
    for t in range(1, p):
        value = (1 + 6656 * pow(t, 6, p)) % p
        if value:
            found.add(pow(value, exponent, p))
        if len(found) == count:
            return set()
    return {pow(t, exponent, p) for t in range(1, p)} - found


if __name__ == "__main__":
    cutoff = 140000
    assert (cutoff - 81) ** 2 > 370 ** 2 * cutoff
    exceptional = {}
    for p in primes_below(cutoff):
        if p >= 5:
            missing = missed_classes(p)
            if missing:
                exceptional[p] = len(missing)
    print(exceptional)
    assert exceptional == {
        7: 3, 11: 1, 13: 2, 31: 10, 61: 6, 101: 1, 151: 51, 181: 2,
        211: 1, 331: 1, 601: 14, 751: 11, 1051: 3, 1201: 3, 1951: 1, 2251: 1
    }
