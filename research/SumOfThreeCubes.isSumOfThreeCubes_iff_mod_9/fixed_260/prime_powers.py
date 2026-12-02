"""Check that every rational companion of 260 at 114 needs two denominator primes."""

import argparse
import ast
from itertools import product
from math import gcd, isqrt
import subprocess

from sympy import divisors, factorint, isprime

MAGNITUDE = 17_575_886


def check_small_denominators():
    assert 36**6 > 108 * MAGNITUDE
    for denominator in range(1, 36):
        target = MAGNITUDE * denominator**3
        for pair_sum in divisors(target):
            discriminant = 4 * (target // pair_sum) - pair_sum**2
            if discriminant < 0 or discriminant % 3:
                continue
            difference = isqrt(discriminant // 3)
            if 3 * difference**2 != discriminant or (pair_sum - difference) % 2:
                continue
            a = (pair_sum + difference) // 2
            b = pair_sum - a
            assert gcd(gcd(a, b), denominator) != 1, (a, b, denominator)


def multiply(left, right):
    a, b = left
    c, d = right
    return a * c - b * d, a * d + b * c - b * d


def norm(pair):
    a, b = pair
    return a*a - a*b + b*b


def split_factors(prime):
    for a in range(isqrt(2 * prime) + 1):
        for b in range(isqrt(2 * prime) + 1):
            if norm((a, b)) == prime:
                return (a, b), (a - b, -b)
    raise ValueError(f"No factor found above {prime}")


def forms():
    assert factorint(MAGNITUDE) == {2: 1, 619: 1, 14197: 1}
    for pair_sum in divisors(MAGNITUDE):
        if pair_sum % 2:
            continue
        quotient = MAGNITUDE // pair_sum
        primes = [p for p in (619, 14197) if quotient % p == 0]
        for selected in product(*(split_factors(p) for p in primes)):
            for unit in ((1, 0), (0, 1), (-1, -1)):
                gamma = unit
                for factor in selected:
                    gamma = multiply(gamma, factor)
                assert norm(gamma) == quotient
                yield gamma[0], gamma[1], pair_sum


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gp", default="gp")
    args = parser.parse_args()
    check_small_denominators()
    rows = list(forms())
    assert len(rows) == len(set(rows)) == 27
    gp = [
        "run(g,h,s)={",
        "  my(f=(g+h)*(x^3-3*x+1)+(g-2*h)*(3*x^2-3*x));",
        "  print([g,h,s,thue(thueinit(f,1),s)]);",
        "};",
        *(f"run({g},{h},{s});" for g, h, s in rows),
        "quit",
    ]
    result = subprocess.run(
        [args.gp, "-fq", "-s", "160M"],
        input="\n".join(gp) + "\n", text=True, capture_output=True, check=True,
    )
    if result.stderr.strip():
        raise RuntimeError(result.stderr)
    reports = [ast.literal_eval(line) for line in result.stdout.splitlines()]
    assert reports == [[g, h, s, []] for g, h, s in rows], reports
    a, b, d = 379_537_285_799, -380_147_668_081, 246_795_763
    assert a**3 + b**3 == -MAGNITUDE*d**3 and gcd(gcd(a, b), d) == 1
    assert d == 79 * 3_123_997 and isprime(79) and isprime(3_123_997)
    print("All 27 certified Thue solution lists are empty. The minimum number of denominator primes is two.")


if __name__ == "__main__":
    main()
