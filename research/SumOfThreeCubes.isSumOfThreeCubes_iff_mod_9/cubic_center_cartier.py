"""Verify finite-field Cartier exclusions for the cubic's center and its quadratic tail."""

from functools import lru_cache
from itertools import product

from sympy import Matrix, primitive_root


def multiply(left, right, p):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return [value % p for value in result]


def power(poly, exponent, p):
    result = [1]
    while exponent:
        if exponent % 2:
            result = multiply(result, poly, p)
        exponent //= 2
        if exponent:
            poly = multiply(poly, poly, p)
    return result


@lru_cache(maxsize=None)
def twists(p):
    g = int(primitive_root(p))
    return [(k, p - 2 - sum((x**3+y**3-k) % p == 0 for x, y in product(range(p), repeat=2)))
            for k in [1, g, g*g % p]]


def all_twists_survive(p, third):
    degree = len(third) - 1
    branch = [-value for value in power(third, 3, p)]
    branch[0] += 114
    blocks = []
    for j in [1, 2]:
        size = j * degree - 1
        m = j * (p - 1) // 3
        expansion = power(branch, m, p)
        blocks.append((m, Matrix(size, size, lambda r, i: expansion[(r + 1) * p - 1 - i])))
    return all(any((trace * Matrix.eye(mat.rows) - pow(k, -m, p)*mat).det() % p == 0
                   for m, mat in blocks) for k, trace in twists(p))


def main():
    expected = {7: [(1, 0)], 13: [(1, 0)], 31: [(3, 0)], 37: [], 67: [], 73: []}
    for p, allowed in expected.items():
        g = int(primitive_root(p))
        actual = [(a, c) for a in [1, g] for c in range(p)
                  if all_twists_survive(p, [c, 0, a])]
        assert actual == allowed
        print(f'Quadratic-tail survivors modulo {p}: {actual}')
    p = 7
    units = [(a, c) for a in range(1, p) for c in range(p)
             if all_twists_survive(p, [c, 1, 0, a])]
    assert units == [(1, 4), (2, 1), (4, 2)]
    print(f'Unit cubic survivors modulo 7: {units}')
    for p in [37, 73]:
        assert not any(all_twists_survive(p, [0, 1, 0, a]) for a in range(1,p))
        assert not any(all_twists_survive(p, [0, 0, 0, a]) for a in range(1,p))
        assert not any(all_twists_survive(p, [0, 0, 3*a, -a]) for a in range(1,p))
        print(f'All three zero-center or double-zero residue families excluded modulo {p}.')


if __name__ == '__main__':
    main()
