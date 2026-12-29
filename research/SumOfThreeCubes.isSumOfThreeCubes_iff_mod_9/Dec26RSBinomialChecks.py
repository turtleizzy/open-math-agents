"""Finite counts in the binomial-total argument. Standard Python 3.10+."""
from fractions import Fraction as F
from math import gcd

# Gram rows for the six vectors A0,A1,A2,A3,B0,B3 (d >= 7).
seed = [30, 61, 11, 55, 43, 26]


def pair(row, x):
    return (x & row).bit_count() & 1


def table(rows):
    # Values of the polar form and quadratic form on all binary vectors.
    ans = [(0, 0)]
    for row in rows:
        ans += [(r ^ row, q ^ 1 ^ pair(row, x)) for x, (r, q) in enumerate(ans)]
    assert len(set(r for r, _ in ans)) == len(ans)
    return ans


T = table(seed)
C = {1 << i for i in range(6)}
while True:
    adds = {x ^ y for x in C for y in C if pair(T[x][0], y)}
    if adds <= C:
        break
    C |= adds
assert C == {x for x, (_, q) in enumerate(T) if q}
assert len(C) == 36
print('Seed checked.')


def cycles(P, O):
    left = set(O)
    count = 0
    while left:
        count += 1
        x = left.pop()
        y = P[x]
        while y != x:
            left.remove(y)
            y = P[y]
    return count


def orbits(perms):
    left = set(range(1, 256))
    while left:
        x = next(iter(left))
        stack = [x]
        orbit = {x}
        while stack:
            z = stack.pop()
            for P in perms:
                y = P[z]
                if y not in orbit:
                    orbit.add(y)
                    stack.append(y)
        left -= orbit
        yield orbit


def rotate(x):
    # Four bits, the fifth basis vector is the sum of the other four.
    return ((x << 1) & 15) ^ (15 if (x & 8) else 0)


def gram(i, j):
    a, x = divmod(i, 4)
    b, y = divmod(j, 4)
    if a > b:
        return gram(j, i)
    return (y-x) % 5 in ((1, 4) if a == b else (0, 4))


rows = [sum(int(gram(i, j)) << j for j in range(8)) for i in range(8)]
T = table(rows)
S = [rotate(x & 15) + 16*rotate(x >> 4) for x in range(256)]
A = [x ^ pair(rows[0], x) for x in range(256)]
for j in range(5):
    b = (1 << (j+4)) if j < 4 else 240
    B = [x ^ (b*pair(T[b][0], x)) for x in range(256)]
    R = [B[A[S[x]]] for x in range(256)]
    values = []
    for O in orbits([S, A, B]):
        g2 = 2 + 2*len(O) - sum(cycles(P, O) for P in [S, A, B, R])
        assert g2 > 2 and not g2 % 2
        values.append((len(O), g2//2))
    print('Offset', j, 'orbit sizes and genera', sorted(values))


def dim(k, j):
    g = gcd(k, j)
    return 2*(g-1+int((k//g) % 2 == 0))


def bounds(d):
    e = d-3
    n = 2*d - (2 if d % 2 else (4 if d % 4 else 6))
    M = 2**(n-1) - 2**(n//2-1) - 1

    def fixed(k):
        return min(F(1), F(2**k-1, M))

    a = sum(fixed(dim(d, j)) for j in range(d))/d
    b = sum(fixed(n-2*e+dim(e, j)+2*int(j % 3 == 0)) for j in range(3*e))/(3*e)
    c = F(1, 2) + F(2**(n//2), 2*M)
    return a, b, c


for d in [7, 8, 10, 11]:
    s = sum(bounds(d))
    assert s < 1
    print('d', d, 'sum', s)

# Mixed powers. The larger of the two caps has degree five in
# the small case. Its two individual lift families are used here.
def mixedgram(i, j):
    a, x = divmod(i, 4)
    b, y = divmod(j, 4)
    if a > b:
        return mixedgram(j, i)
    return (y-x) % 5 in ((1, 4) if a == b else (0, 1, 2, 3))


rows = [sum(int(mixedgram(i, j)) << j for j in range(8)) for i in range(8)]
T = table(rows)
A = [x ^ pair(rows[0], x) for x in range(256)]
for j in range(5):
    b = (1 << (j+4)) if j < 4 else 240
    B = [x ^ (b*pair(T[b][0], x)) for x in range(256)]
    R = [B[A[S[x]]] for x in range(256)]
    values = []
    for O in orbits([S, A, B]):
        g2 = 2 + 2*len(O) - sum(cycles(P, O) for P in [S, A, B, R])
        assert g2 > 2 and not g2 % 2
        values.append((len(O), g2//2))
    print('Mixed offset', j, 'orbit sizes and genera', sorted(values))

# Six-vector seed for step-three differences on the degree-five cap.
seed5 = [10, 29, 50, 19, 46, 20]
T = table(seed5)
C = {1 << i for i in range(6)}
while True:
    adds = {x ^ y for x in C for y in C if pair(T[x][0], y)}
    if adds <= C:
        break
    C |= adds
assert C == {x for x, (_, q) in enumerate(T) if q}
assert len(C) == 36
print('Degree-five seed checked.')
