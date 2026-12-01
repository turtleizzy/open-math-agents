"""Verify the finite part of the A167485 covering proof using integer arithmetic."""

import json
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path


def primes_below(n):
    sieve = bytearray([1]) * n
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(n - 1) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((n - 1 - p * p) // p + 1)
    return [p for p in range(n) if sieve[p]]


cert = json.loads(Path(__file__).with_name('finite-seeds.json').read_text())


@cache
def check_prime(p):
    if p == 2:
        return
    a, factors = cert['pratt'][str(p)]
    assert p >= 3 and 1 < a < p and factors
    assert all(2 <= q < p and e >= 1 for q, e in factors)
    assert prod(q**e for q, e in factors) == p - 1
    assert pow(a, p - 1, p) == 1
    for q, _ in factors:
        check_prime(q)
        assert gcd(pow(a, (p - 1) // q, p) - 1, p) == 1


def seed_interval(e, r, pairs):
    b = 2**e
    members = [u for pair in pairs for u in pair] + [r]
    assert len(set(members)) == len(members)
    for p in members:
        check_prime(p)
        assert b <= p <= 2 * b
    total = 0
    lower = 0
    for p, q in pairs:
        step, rem = divmod(q - p, 2)
        assert rem == 0 and 1 <= step <= total + 1
        total += step
        lower += p
    assert r % 2 == 1 and 2 * total - r >= 4 * b
    t = 2 * e - 1
    threshold = (2**t) // (4 * t)
    assert t >= 3 and threshold > 2 * b
    return lower + r + 1, threshold**2 + 1


def small_cases(n):
    mask = (1 << (n + 1)) - 1
    covered = 0
    for b in (3, 4, 5, 7, 11, 17, 23, 31, 47):
        reachable = 1
        for p in primes_below(b * b):
            if p >= b:
                reachable = (reachable | (reachable << p)) & mask
        covered |= reachable << 1
    for m in (1, 2, 4, 8, 12, 20):
        value = 0
        covered |= 1
        for d in range(1, m + 1):
            if m % d == 0:
                value += d
                covered |= 1 << value
    assert [i for i in range(n + 1) if not (covered >> i) & 1] == [2, 5]


def main():
    intervals = [seed_interval(*s) for s in cert['stages']]
    small_cases(intervals[0][0])
    for (_, end), (start, _) in zip(intervals, intervals[1:]):
        assert start <= end + 1
    assert intervals[-1][1] >= 2**256 + 1
    for stage, (a, b) in zip(cert['stages'], intervals):
        print(f'2^{stage[0]}: [{a}, {b}]')
    print('Startup and all four bridges verified.')


if __name__ == '__main__':
    main()
