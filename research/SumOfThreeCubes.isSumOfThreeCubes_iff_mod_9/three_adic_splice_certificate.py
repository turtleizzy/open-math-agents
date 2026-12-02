"""Exact endpoint arithmetic for the 3-adic part of the prime-progression argument."""

from ast import literal_eval
from math import gcd
from pathlib import Path
import re


def unit_part(value):
    if not value:
        raise ValueError("A 3-adic unit part of zero was requested.")
    while value % 3 == 0:
        value //= 3
    return value


def unit_class(value):
    assert value % 3
    return min(value % 9, (-value) % 9)


def normalize_at_three(point):
    content = gcd(*point)
    factor = content // unit_part(content)
    return tuple(v // factor for v in point)


def evaluate(coefficients, variable):
    value = 0
    for coefficient in coefficients:
        value = value * variable + coefficient
    return value


def seed(n, scale):
    source = Path(__file__).with_name("SeedCoefficients.lean").read_text()
    found = re.search(rf"def family{n}\b.*?\n  !(\[.*?\]\])\n", source, re.DOTALL)
    rows = literal_eval(found[1])
    endpoint = [evaluate(row, n * scale**3) for row in rows]
    endpoint[3] *= scale
    return normalize_at_three(endpoint), unit_part(rows[0][-1]) % 9, 2


def on_surface(n, point):
    return sum(x**3 for x in point[:3]) == n * point[3] ** 3


def tangent(point, initial_scale, infinity, weight):
    pivot = next(i for i in range(3) if i != infinity)
    others = [i for i in range(3) if i != pivot]
    direction = [point[pivot] ** 2] * 3 + [0]
    direction[others[0]] *= weight
    direction[pivot] = -weight*point[others[0]]**2-point[others[1]]**2
    polar = sum(p * u**2 for p, u in zip(point, direction))
    value = sum(u**3 for u in direction)
    new = [value * p - 3 * polar * u for p, u in zip(point, direction)]
    return normalize_at_three(new), initial_scale**7 % 9, infinity


def affine_chord(n, state, scale, perm):
    p, e, first_omit = state
    q, f, second_omit = seed(n, scale)
    q = tuple(q[i] for i in perm) + (q[3],)
    second_omit = perm.index(second_omit)
    assert first_omit != second_omit
    def polar(a, b):
        return sum(a[i]**2*b[i] for i in range(3)) - n*a[3]**2*b[3]
    a, b = polar(q, p), polar(p, q)
    endpoint = normalize_at_three(tuple(a*x-b*y for x, y in zip(p, q)))
    new_omit = next(i for i in range(3) if i not in (first_omit, second_omit))
    return endpoint, (e*f)**2 % 9, new_omit


def final_class(state, omit, u, v):
    point, initial_scale, infinity = state
    assert omit != infinity
    s = unit_part(sum(point[:3]) - point[omit])
    gamma = s * pow(initial_scale, -2, 27)
    a, b, c, d = [gamma * q % 27 for q in point]
    assert d % 3
    # The final coordinate transposition has been absorbed in the direction.
    center = [a, b, c]
    pivot = next(i for i in range(3) if center[i] % 3)
    i, j = [p for p in range(3) if p != pivot]
    direction = [0, 0, 0]
    direction[i], direction[j] = u, v
    direction[pivot] = -(u * center[i] ** 2 + v * center[j] ** 2) * pow(center[pivot], -2, 27) % 27
    assert sum(p**2 * w for p, w in zip(center, direction)) % 27 == 0
    factor = 3 if all(p % 3 for p in center) else 1
    raw = d * sum(w**3 for w in direction)
    assert raw % factor == 0
    return unit_class(raw // factor)


# (target, seed scale, tangent iterations or (second scale, permutation), omitted
# coordinate of the final auxiliary infinity, two free tangent coordinates, class)
ROWS = [
    (1,1,0,0,1,1,2), (1,1,0,1,1,1,1), (1,4,0,1,1,1,4),
    (2,1,0,0,0,1,1), (2,-2,0,0,0,1,2), (2,-2,0,1,0,1,4),
    (3,1,0,0,1,1,4), (3,1,1,0,1,1,1), (3,1,2,0,1,1,2),
    (6,1,(-97,(0,2,1)),1,1,1,4), (6,1,(-2,(1,2,0)),1,1,1,2),
    (6,1,(4,(0,2,1)),1,1,1,1),
    (12,1,0,0,1,1,4), (12,1,1,0,1,1,2), (12,1,2,0,1,1,1),
]


def verify():
    found = {}
    for n, scale, op, omit, u, v, expected in ROWS:
        state = seed(n, scale)
        if isinstance(op, tuple):
            state = affine_chord(n, state, *op)
        else:
            for iteration in range(op):
                state = tangent(*state, 1 if iteration==0 else 28)
        assert on_surface(n, state[0])
        value = final_class(state, omit, u, v)
        assert value == expected, (n, scale, op, value, expected)
        found.setdefault(n, []).append(value)
    assert all(set(values)=={1,2,4} for values in found.values())
    return found


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without the optimization flag to check the assertions.")
    print(verify())
