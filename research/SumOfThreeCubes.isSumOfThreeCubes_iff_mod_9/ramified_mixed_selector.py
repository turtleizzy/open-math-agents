"""Recover the verified mixed-selector cancellation from a normalized integer input (u,d,w)."""
from math import isqrt


def select(u, w, d=1):
    """Try signed square roots and both pairings on the two opposite-residue branches."""
    if d % 3 == 2 and w % 3 == 1:
        result = select(-u, -w, -d)
        return tuple(-coordinate for coordinate in result) if result is not None else None
    if d % 3 != 1 or u % 3 == 0 or w % 3 != 2:
        return None
    radicand, remainder = divmod((2*u - 3*d)**2 + 47*d*d, 24)
    if remainder:
        return None
    root = isqrt(radicand)
    if root*root != radicand or root % 3:
        return None
    residual = d*(u*u - 3*d*u + 9*d*d)
    for j in (root, -root):
        for a, h in ((j + 2*d, j + d), (j - d, j - 2*d)):
            if a == 0:
                continue
            square, remainder = divmod(4*residual - a**3 + h**3 + 3*h*(2*w - h)**2, 3*a)
            if square < 0 or remainder:
                continue
            v = isqrt(square)
            if v*v == square and (a - v) % 2 == 0:
                return (a + v)//2, (a - v)//2, w - h
    return None


if __name__ == '__main__':
    t, u = 0, 8
    for j in range(4):
        v, r = t + 3, t
        for k in range(6):
            w = (r + t + 4)//2
            n = w**3 + u*u - 3*u + 9
            solution = select(u, w)
            assert solution is not None and sum(x**3 for x in solution) == n
            assert 27*n == (u + 3)**3 + (6 - u)**3 + (3*w)**3
            if (j,k) in [(0,1),(1,1)]:
                print(f'u={u}, w={w}, n={n}, output={solution}')
            v, r = (2*t + 9)*v + 2*(t + 4)*r, 2*(t + 5)*v + (2*t + 9)*r
        for _ in range(3):
            t, u = 5*t + 2*u + 9, 12*t + 5*u + 30
    assert select(-1, -1) is None
    u, d, w = 1675, 97, 630135887
    result = select(u, w, d)
    n = w**3 + d*(u*u - 3*d*u + 9*d*d)
    assert result == (592312192,-592311359,630135151)
    assert sum(x**3 for x in result) == n
    assert 27*n == (u + 3*d)**3 + (6*d-u)**3 + (3*w)**3
    print(f'u={u}, d={d}, w={w}, n={n}, output={result}')
    u, d, w = 386, -53, 1399718411
    result = select(u, w, d)
    n = w**3 + d*(u*u - 3*d*u + 9*d*d)
    assert result == (1127626375, -1127626526, 1399718509)
    assert sum(x**3 for x in result) == n
    assert 27*n == (u + 3*d)**3 + (6*d - u)**3 + (3*w)**3
    assert n % 9 == 3 and n % 7 == 2
    print(f'u={u}, d={d}, w={w}, n={n}, output={result}')

    u, d, w = 6715, -1, 19871015785967378851
    result = select(u, w, d)
    n = w**3 + d*(u*u - 3*d*u + 9*d*d)
    assert sorted(result) == sorted((19874637587835780341, -19874637587835777598,
                                     19871015785967376107))
    assert sum(x**3 for x in result) == n and (n - 114) % 63 == 0
    assert 27*n == (u + 3*d)**3 + (6*d - u)**3 + (3*w)**3
    print(f'u={u}, d={d}, w={w}, n={n}, output={result}')
