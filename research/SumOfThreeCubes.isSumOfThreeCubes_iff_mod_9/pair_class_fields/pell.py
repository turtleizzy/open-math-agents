"""Verify the norm identities and residues of an infinite excluded pair-sum family."""
from math import gcd, isqrt
from pathlib import Path

J = -298
H = 57 - J**3
A = 57 * (57 - 2 * J**3)
B = 114 * J * (114 - J**3)
L = 2_929_489
INDEX = 9_953_448
BOUND = 1_000_000


def multiply(x, y, modulus):
    return ((x[0]*y[0] + A*x[1]*y[1]) % modulus,
            (x[0]*y[1] + x[1]*y[0]) % modulus)


def power(x, exponent, modulus):
    y = (1, 0)
    while exponent:
        if exponent % 2:
            y = multiply(y, x, modulus)
        x = multiply(x, x, modulus)
        exponent //= 2
    return y


def pell_unit():
    root = isqrt(A)
    m, divisor, a = 0, 1, root
    old_p, p, old_q, q = 1, a, 0, 1
    while p*p - A*q*q != 1:
        m = divisor*a - m
        divisor = (A - m*m) // divisor
        a = (root + m) // divisor
        old_p, p = p, a*p + old_p
        old_q, q = q, a*q + old_q
    return p, q


def primes(bound):
    values = bytearray([1]) * (bound + 1)
    values[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if values[p]:
            values[p*p::p] = bytes((bound - p*p) // p + 1)
    return (p for p in range(2, bound + 1) if values[p])


def main():
    seed = tuple(map(int, Path(__file__).with_name('pell_seed.txt').read_text().split()))
    unit = pell_unit()
    assert L == 149*19_661
    assert L*(seed[0]**2 - A*seed[1]**2) == B
    assert unit[0]**2 - A*unit[1]**2 == 1
    assert all(value > 0 for value in seed + unit)
    modulus = 114*H*abs(57 + J**3)
    p, q = multiply(seed, power(unit, INDEX, modulus), modulus)
    d = L*q*q % modulus
    assert (modulus,p,q,d) == (79_836_673_975_470_510,30_706_774_089_766_83,
                               41_016_059_627_860_259,43_943_689_451_709_409)
    assert gcd(d,114) == 1 and d%3 == 1 and d%H == 0
    assert gcd(114-J*J*d,57+J**3) == 1
    print('P, Q, d modulo',modulus,'=',p,q,d)
    tested = 0
    for prime in primes(BOUND):
        if prime%3 != 1 or pow(114,(prime-1)//3,prime) in (0,1):
            continue
        _, q = multiply(seed, power(unit, INDEX, prime), prime)
        assert L*q%prime != 0, prime
        tested += 1
    assert tested == 26_029
    print('All',tested,'primes with 114 noncubic through',BOUND,'are coprime to d.')


if __name__ == '__main__':
    main()
