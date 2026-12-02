"""Check noncyclicity of radial quotient point pairs for the stored 114 triples."""
from itertools import permutations
import json
from math import gcd, isqrt
from pathlib import Path


def primes_to(limit):
    return [p for p in range(5, limit + 1) if p % 3 == 2
            and all(p % q for q in range(2, isqrt(p) + 1))]


def add(left, right, prime):
    if left is None:
        return right
    if right is None:
        return left
    x, y = left
    u, v = right
    if x == u:
        if (y + v) % prime == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, prime)
    else:
        slope = (v - y) * pow(u - x, -1, prime)
    z = (slope * slope - x - u) % prime
    return z, (slope * (x - z) - y) % prime


def times(point, scalar, prime):
    value = None
    while scalar:
        if scalar % 2:
            value = add(value, point, prime)
        scalar //= 2
        point = add(point, point, prime)
    return value


def check_pair(left, right, primes, n):
    d, e = left[3], right[3]
    paired = list(zip(left[:3], right[:3]))
    a = n * d**3
    b = sum(x*x*y for x, y in paired)
    c = sum(x*y*y for x, y in paired)
    f = n * e**3
    delta = a*a*f*f - 6*a*b*c*f - 3*b*b*c*c + 4*a*c**3 + 4*b**3*f
    assert delta
    xnums = (b*b-a*c, c*c-b*f)
    gnums = (3*a*b*c-a*a*f-2*b**3, 2*c**3-3*b*c*f+a*f*f)
    first = None
    for prime in primes:
        if delta * n * d * e % prime == 0:
            continue
        constant = delta * n**2 * pow(4, -1, prime) % prime
        # x -> x^3 is bijective and hence the group has prime+1 elements.
        root = pow(-constant % prime, (2*prime-1)//3, prime)
        bits = []
        for num, denominator in zip(xnums, (d, e)):
            diff = (num - root*denominator**2) % prime
            square_class = diff or 3*root**2
            bits.append(int(pow(square_class, (prime-1)//2, prime) == prime-1))
        if bits == [0, 0] or bits == first:
            continue
        # Independently verify the characters actually used through elliptic
        # addition. Multiplication by (prime+1)/2 maps into {O,(root,0)}.
        for xnum, gnum, denominator, bit in zip(xnums, gnums, (d, e), bits):
            x = xnum * pow(denominator**2, -1, prime) % prime
            y = gnum * pow(2*denominator**3, -1, prime) % prime
            assert (y*y-x*x*x-constant) % prime == 0
            image = times((x, y), (prime+1)//2, prime)
            assert image == ((root, 0) if bit else None)
        if first is not None:
            return prime
        first = bits
    raise AssertionError((left, right, "no noncyclicity witness"))


def main():
    n = 114
    points = json.loads(Path(__file__).with_name("points.json").read_text())
    assert len(points) == 208 and len(set(map(tuple, points))) == len(points)
    for x, y, z, d in points:
        assert d > 0 and gcd(x, y, z, d) == 1 and x**3 + y**3 + z**3 == n*d**3
    primes = primes_to(167)
    checked = largest = 0
    for i, left in enumerate(points):
        for right in points[:i]:
            if gcd(left[3], right[3]) != 1:
                continue
            for perm in permutations(right[:3]):
                witness = check_pair(left, (*perm, right[3]), primes, n)
                largest = max(largest, witness)
                checked += 1
    assert (checked, largest) == (46176, 167)
    print(f"Verified {checked} noncyclic pairs using reduction primes at most {largest}.")


if __name__ == "__main__":
    main()
