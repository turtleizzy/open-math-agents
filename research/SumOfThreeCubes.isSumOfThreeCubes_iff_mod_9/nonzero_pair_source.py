"""Exact projective group arithmetic for the vertical tangent plane at (5626/5,-6251/5,809)."""
from functools import reduce
from fractions import Fraction
from math import factorial, gcd, lcm

A, B, C, c = 5626, -6251, 5, 809
N = 114 - c**3
h = A**3 - B**3
k = 3 * A * B
a, b, f = N * h, -N * k, c**3


def equation(point):
    m, z, l = point
    return a*m**3 + b*m**2*l + f*l**3 - z**3


def gradient(point):
    m, z, l = point
    return 3*a*m*m + 2*b*m*l, -3*z*z, b*m*m + 3*f*l*l


def dot(left, right):
    return sum(x*y for x, y in zip(left, right))


def normalize(point, prime):
    if prime:
        residues = [x % prime for x in point]
        first = next(x for x in residues if x)
        return tuple(x * pow(first, -1, prime) % prime for x in residues)
    content = reduce(gcd, point)
    sign = 1 if next(x for x in reversed(point) if x) > 0 else -1
    return tuple(sign*x//content for x in point)


def third(left, right, prime=None):
    if left != right:
        u = dot(gradient(right), left)
        v = dot(gradient(left), right)
        return normalize([u*x-v*y for x, y in zip(left, right)], prime)
    grad = gradient(left)
    for i, j in [(0, 1), (0, 2), (1, 2)]:
        direction = [0, 0, 0]
        direction[i], direction[j] = grad[j], -grad[i]
        if prime:
            direction = [x % prime for x in direction]
        if not any(direction):
            continue
        direction = normalize(direction, prime)
        if direction == left:
            continue
        u = equation(direction)
        v = dot(gradient(direction), left)
        point = [u*x-v*y for x, y in zip(left, direction)]
        if prime:
            point = [x % prime for x in point]
        if any(point):
            return normalize(point, prime)
    raise ArithmeticError('degenerate tangent')


def multiples(count, prime=None):
    origin = normalize((0, c, 1), prime)
    point = origin
    generator = third(origin, origin, prime)
    for _ in range(count):
        assert equation(point) == 0 if prime is None else equation(point) % prime == 0
        yield point
        point = third(origin, third(point, generator, prime), prime)


def integral_coordinates(point):
    m_num, z_num, denominator = point
    m = Fraction(m_num, denominator)
    z = Fraction(z_num, denominator)
    x, y = (A+B*B*m)/C, (B-A*A*m)/C
    assert x**3 + y**3 + z**3 == 114
    assert A*A*x + B*B*y == N*C*C
    common = lcm(x.denominator, y.denominator, z.denominator)
    return tuple(int(t*common) for t in (x,y,z)), common


if __name__ == '__main__':
    assert A**3 + B**3 == C**3*N
    for p, order in [(11, 2), (17, 18)]:
        assert 3*a*f*(4*b**3+27*a**2*f) % p
        points = list(multiples(order+1, p))
        assert points[0] == points[-1] and points[0] not in points[1:-1]
        print(f'generator order at {p} is {order}')
    points = list(multiples(5))
    nums, denominator = integral_coordinates(points[4])
    assert denominator.bit_length() == 2055
    assert gcd(denominator, factorial(17538)) == 1
    assert denominator % 17539 == 0
    print(f'common denominator has {denominator.bit_length()} bits and least prime factor 17539')
