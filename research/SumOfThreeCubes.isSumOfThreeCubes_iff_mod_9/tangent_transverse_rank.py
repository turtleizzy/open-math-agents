"""Exact finite-field rank certificate for the moving tangent planes, using Python's standard library."""

from itertools import combinations_with_replacement

P = 11
REDUCE = bytes(i % P for i in range(256))


def multiply(left, right):
    product = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            product[i+j] += a*b
    return [n % P for n in product]


def evaluate(poly, t):
    return sum(a * t**i for i, a in enumerate(poly)) % P


def kernel(matrix):
    rows = [row[:] for row in matrix]
    pivots = []
    for col in range(len(rows[0])):
        r = len(pivots)
        pick = next((j for j in range(r, len(rows)) if rows[j][col]), None)
        if pick is None:
            continue
        rows[pick], rows[r] = rows[r], rows[pick]
        inv = pow(rows[r][col], -1, P)
        rows[r] = [a*inv % P for a in rows[r]]
        for j, row in enumerate(rows):
            if j != r:
                value = row[col]
                rows[j] = [(a-value*b) % P for a, b in zip(row, rows[r])]
        pivots.append(col)
    basis = []
    for col in range(len(rows[0])):
        if col not in pivots:
            v = [0] * len(rows[0])
            v[col] = 1
            for j, pivot in enumerate(pivots):
                v[pivot] = -rows[j][col] % P
            basis.append(v)
    return basis


def tangent_data(center):
    a, b, c = center
    directions = ([0, c*c], [c*c, 0], [-b*b, -a*a])
    squares = [multiply(v, v) for v in directions]
    cubes = [multiply(v, s) for v, s in zip(directions, squares)]
    g = [sum(values) % P for values in zip(*cubes)]
    polar = [sum(k*w for k, w in zip(center, values)) % P for values in zip(*squares)]
    coords = [[(k*x - 3*y) % P for x, y in zip(g, multiply(v, polar))]
              for k, v in zip(center, directions)] + [g]
    weights = (1, 1, 1, -sum(k**3 for k in center))
    grad = [[k*x % P for x in multiply(v, v)] for k, v in zip(weights, coords)]
    mat = [[0]*16 for _ in range(10)]
    for j in range(4):
        for i in range(4):
            for e, x in enumerate(grad[j]):
                mat[i+e][4*j+i] = x
    basis = kernel(mat)
    assert len(basis) == 6
    origin = sum(coords, [])
    assert all(sum(a*b for a, b in zip(row, origin)) % P == 0 for row in mat)
    for i in range(len(basis)):
        trial = [origin] + basis[:i] + basis[i+1:]
        if len(kernel(trial)) == 10:  # six independent rows in sixteen variables
            basis = trial
            break
    else:
        raise AssertionError('the diagonal vector is missing from the polar basis')
    return basis, weights


def polarized_equations(basis, weights):
    equations = [dict() for _ in range(10)]
    for triple in combinations_with_replacement(range(6), 3):
        mult = (1, 3, 6)[len(set(triple))-1]
        coeffs = [0]*10
        for i, wt in enumerate(weights):
            a, b, c = [basis[j][4*i:4*i+4] for j in triple]
            for k, value in enumerate(multiply(multiply(a, b), c)):
                coeffs[k] += mult*wt*value
        for k, value in enumerate(coeffs):
            if value % P:
                equations[k][triple] = value % P
        # Independently evaluate the trilinear coefficient at ten distinct
        # points. Its degree is at most nine, so equality there suffices.
        for t in range(10):
            check = 0
            for i, wt in enumerate(weights):
                a, b, c = [evaluate(basis[j][4*i:4*i+4], t) for j in triple]
                check += mult*wt*a*b*c
            assert evaluate(coeffs, t) == check % P
    return equations


def packed(row):
    return int.from_bytes(bytes(row), 'little')


def reduced(value, width):
    return int.from_bytes(value.to_bytes(width, 'little').translate(REDUCE), 'little')


def row_reduce(pivots, row, width, insert):
    # Each base-256 digit is a residue. Every coordinate before reduction
    # lies between 0 and 110, so addition and scalar products have no carries.
    while row:
        col = ((row & -row).bit_length() - 1) // 8
        coefficient = (row >> (8*col)) & 255
        if col not in pivots:
            if insert:
                pivots[col] = reduced(pow(coefficient, -1, P)*row, width)
            return col
        row = reduced(row+(P-coefficient)*pivots[col], width)
    return None


def minor_determinant(rows):
    """Ordinary row Gaussian elimination in the fixed square minor."""
    n = len(rows)
    det = 1
    for i in range(n):
        pick = next(j for j in range(i, n) if (rows[j] >> (8*i)) & 255)
        if pick != i:
            rows[pick], rows[i] = rows[i], rows[pick]
            det = -det
        a = (rows[i] >> (8*i)) & 255
        det = det*a % P
        normalized = reduced(pow(a, -1, P)*rows[i], n)
        for j in range(i+1, n):
            b = (rows[j] >> (8*i)) & 255
            if b:
                rows[j] = reduced(rows[j] + (P-b)*normalized, n)
    return det


def certificate(center, expected_rank):
    basis, weights = tangent_data(center)
    equations = polarized_equations(basis, weights)
    columns = list(combinations_with_replacement(range(6), 6))
    positions = {monomial: i for i, monomial in enumerate(columns)}
    pivots = {}
    independent = []
    for factor in combinations_with_replacement(range(6), 3):
        for eq in equations:
            row = bytearray(len(columns))
            for key, value in eq.items():
                row[positions[tuple(sorted(factor+key))]] = value
            if row_reduce(pivots, packed(row), len(columns), True) is not None:
                independent.append(row)
    assert len(columns) == 462 and len(pivots) == expected_rank
    if expected_rank == 451:
        for i in range(1, 6):
            row = 1 << (8*positions[(i,)*6])
            assert row_reduce(pivots, row, len(columns), False) is None
    cols = sorted(pivots)
    minor = [packed([row[col] for col in cols]) for row in independent]
    det = minor_determinant(minor)
    assert det != 0
    print(f'center {center}, polar kernel dimension 6, Macaulay rank {len(pivots)}/{len(columns)}, minor determinant {det} mod {P}')
    if expected_rank == 451:
        print('all five transverse sixth powers are in the row space')


if __name__ == '__main__':
    certificate((-2, 3, 1), 451)
    certificate((1, 0, 2), 448)
