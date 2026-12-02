"""Saturated, Gauss-reduced plane bases for rational pairs, using only integers."""
from dataclasses import dataclass
from itertools import permutations
import json
from math import gcd
from pathlib import Path


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return (b*f-c*e, c*d-a*f, a*e-b*d)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def bezout(a, b):
    r, s = abs(a), abs(b)
    x, y, u, v = 1, 0, 0, 1
    while s:
        q = r // s
        r, s = s, r-q*s
        x, u = u, x-q*u
        y, v = v, y-q*v
    return x if a >= 0 else -x, y if b >= 0 else -y


def basis(normal):
    normal = tuple(normal)
    a, b, c = normal
    g = gcd(a, b)
    if g:
        j, k = bezout(a, b)
        u, v = (-b//g, a//g, 0), (-c*j, -c*k, g)
    else:
        u, v = (1, 0, 0), (0, c, 0)
    while True:
        if dot(u, u) > dot(v, v):
            u, v = v, tuple(-x for x in u)
        norm, product = dot(u, u), dot(u, v)
        if 2*abs(product) <= norm:
            break
        q = (2*product+norm)//(2*norm)
        v = tuple(b-q*a for a, b in zip(u, v))
    assert cross(u, v) == normal
    return u, v


def coordinates(p, u, v, normal):
    index = dot(normal, normal)
    numerators = dot(cross(p, v), normal), dot(cross(u, p), normal)
    assert all(t % index == 0 for t in numerators)
    x, y = (t//index for t in numerators)
    assert tuple(x*a+y*b for a, b in zip(u, v)) == tuple(p)
    return x, y


@dataclass(frozen=True)
class Plane:
    normal: tuple
    basis: tuple
    form: tuple  # (A,B,C,D) for A*x^3+3*B*x^2*y+3*C*x*y^2+D*y^3
    delta: int   # ordinary binary cubic discriminant is -27*delta
    left: tuple  # (x,y,d) in the chosen plane basis
    right: tuple


def from_pair(left, right, n=114):
    normal = cross(left[:3], right[:3])
    index = gcd(*normal)
    if index == 0:
        raise ValueError("The representatives are linearly dependent")
    normal = tuple(t//index for t in normal)
    u, v = basis(normal)
    a = sum(x**3 for x in u)
    b = sum(x*x*y for x, y in zip(u, v))
    c = sum(x*y*y for x, y in zip(u, v))
    d = sum(y**3 for y in v)
    h, j, k = (x**3 for x in normal)
    delta = (h+j+k)**2-4*(h*j+j*k+k*h)
    assert delta == a*a*d*d-6*a*b*c*d-3*b*b*c*c+4*a*c**3+4*b**3*d
    reps = []
    for point in (left, right):
        x, y = coordinates(point[:3], u, v, normal)
        denominator = point[3]
        assert gcd(x, y, denominator) == 1
        assert a*x**3+3*b*x*x*y+3*c*x*y*y+d*y**3 == n*denominator**3
        reps.append((x, y, denominator))
    return Plane(normal, (u, v), (a, b, c, d), delta, *reps)


def all_planes():
    points = json.loads(Path(__file__).with_name("points.json").read_text())
    for i, left in enumerate(points):
        for j, right in enumerate(points[:i]):
            if gcd(left[3], right[3]) != 1:
                continue
            for k, perm in enumerate(permutations(right[:3])):
                yield (i, j, k), from_pair(left, (*perm, right[3]))


if __name__ == "__main__":
    count = sum(1 for _, _ in all_planes())
    assert count == 46176
    print(f"Verified saturated plane bases and both input coordinates for {count} pairs.")
