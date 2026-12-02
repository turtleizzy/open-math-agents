"""Check the moving-prime local test for every source of height up to 10^10.

Lattice reduction only finds prospective certificates. Their soundness follows
from the exact determinant, norm and modular checks in certified_bound.
"""

from functools import cache
from itertools import product
from json import loads
from pathlib import Path

from check_high_prime_directions import check, local_mask


SOURCE_HEIGHT = 10**10


def dot(a, b):
    return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]


def cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2],
            a[0]*b[1] - a[1]*b[0])


def reduce_row(row, other, numerator, denominator):
    multiple = (2*numerator + denominator) // (2*denominator)
    return tuple(x - multiple*y for x, y in zip(row, other))


def reduce_basis(rows):
    """Exact three-dimensional LLL with parameter 3/4."""
    basis = list(rows)
    k = 1
    while k < 3:
        g00 = dot(basis[0], basis[0])
        g01 = dot(basis[0], basis[1])
        g11 = dot(basis[1], basis[1])
        if k == 2:
            numerator = dot(basis[2], basis[1])*g00 - dot(basis[2], basis[0])*g01
            denominator = g00*g11 - g01*g01
            basis[2] = reduce_row(basis[2], basis[1], numerator, denominator)
        basis[k] = reduce_row(basis[k], basis[0], dot(basis[k], basis[0]), g00)
        if k == 1:
            ordered = 4*dot(basis[1], basis[1]) >= 3*g00
        else:
            projected = dot(basis[2], basis[2])*g00 - dot(basis[2], basis[0])**2
            ordered = 4*projected >= 3*(g00*g11-g01*g01)
        if ordered:
            k += 1
        else:
            basis[k-1], basis[k] = basis[k], basis[k-1]
            k = max(1, k-1)
    return basis


def certified_bound(directions):
    # The lattice defined by all middle polars vanishing modulo q has
    # first coordinate equal to C*second + D*third modulo the prime product.
    modulus, second, third = 1, 0, 0
    for q, u, h in directions:
        coefficient = -pow(u*u, -1, q)
        inverse = pow(modulus, -1, q)
        second += modulus * (((coefficient*(3-u)**2-second)*inverse) % q)
        third += modulus * (((coefficient*(3*h)**2-third)*inverse) % q)
        modulus *= q
    basis = reduce_basis([(modulus, 0, 0), (second, 1, 0), (third, 0, 1)])
    normals = [cross(basis[(i+1) % 3], basis[(i+2) % 3]) for i in range(3)]

    # Independent normals, each proportional to the polar row modulo every q.
    assert abs(dot(normals[0], cross(normals[1], normals[2]))) == modulus**2
    for q, u, h in directions:
        polar = (u*u, (3-u)**2, (3*h)**2)
        assert polar[0] % q != 0
        for w in normals:
            assert all(x % q == 0 for x in cross(polar, w))
    max_norm = max(sum(map(abs, w)) for w in normals)
    return (modulus - 1) // max_norm


def verify_source_bound(directions, groups, source_height):
    classes = [(b, c) for b, c in product(range(81), range(27))
               if (b+c**3) % 9 in (2, 3, 6, 7)]
    squares = {z*z % 243 for z in range(243)} - {0}
    masks = [local_mask(*d, classes, squares) for d in directions]
    choices = []
    for group in groups:
        triples = group["triples"]
        intersections = [masks[i] & masks[j] & masks[k] for i, j, k in triples]
        choices.append([
            next(tuple(t) for t, m in zip(triples, intersections) if (m >> i) & 1)
            for i in range(len(classes))])

    @cache
    def bound(ids):
        return certified_bound([directions[i] for i in ids])

    def verify_tree(profile, ids):
        if len(ids) >= 2 and bound(ids) >= source_height:
            return
        assert len(ids) < len(profile)
        for i in profile[len(ids)]:
            verify_tree(profile, ids+(i,))

    profiles = set(zip(*choices))
    for profile in profiles:
        verify_tree(profile, ())
    print(f"Checked {len(profiles)} profiles and {bound.cache_info().misses} "
          f"congruence lattices through source height {source_height}.")


def check_source_bound():
    check()
    data = loads(Path(__file__).with_name("high_prime_directions.json").read_text())
    verify_source_bound(data["directions"], data["groups"][1:], SOURCE_HEIGHT)


if __name__ == "__main__":
    check_source_bound()
