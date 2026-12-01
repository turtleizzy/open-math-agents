"""Finite part of Somu and Tran's Conjecture 14. Run with Python 3."""

from math import isqrt


def polygonal(s, k):
    return (s - 2) * k * (k - 1) // 2 + k


def practical(n):
    """Compute distinct-divisor subset sums from the defining condition."""
    divisors = set()
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            divisors.update((d, n // d))
    attainable = 1
    for d in sorted(divisors):
        attainable |= attainable << d
    return attainable & ((1 << (n + 1)) - 1) == (1 << (n + 1)) - 1


def spread(bits, shifts):
    result = 0
    for shift in shifts:
        result |= bits << shift
    return result


def covering_residues(s, modulus, index_limit):
    residues = {polygonal(s, k) % modulus for k in range(index_limit)}
    pair_sums = spread(spread(1, residues), residues)
    mask = (1 << modulus) - 1
    return (pair_sums | (pair_sums >> modulus)) & mask == mask


def main():
    seed_bits = sum(1 << p for p in range(1, 513) if practical(p))
    for s, cutoff in ((4, 450), (5, 248832), (6, 524288),
                      (7, 32768), (8, 5832), (10, 32768)):
        shapes = []
        k = 0
        while polygonal(s, k) <= cutoff:
            shapes.append(polygonal(s, k))
            k += 1
        mask = (1 << (cutoff + 1)) - 2
        represented = spread(spread(seed_bits, shapes), shapes)
        if represented & mask != mask:
            raise ValueError(f"Missing representation for order {s}")
        print(f"s={s:2}: all {cutoff:6} positive integers represented")

    for s in (7, 10):
        for a in range(8, 14):
            modulus = 2 ** a
            if not covering_residues(s, modulus, modulus // 4):
                raise ValueError(f"Missing residue for s={s}, M={modulus}")
        print(f"s={s:2}: all residues covered at exponents 8 through 13")

    for a, bound in ((4, 30), (5, 89), (6, 266), (7, 796)):
        modulus = 2 * 3 ** a
        if 11 * (bound - 1) >= 2 * modulus or not covering_residues(8, modulus, bound):
            raise ValueError(f"Octagonal residue or size check failed at M={modulus}")
    print("s= 8: all residues covered at exponents 4 through 7")


if __name__ == "__main__":
    main()
