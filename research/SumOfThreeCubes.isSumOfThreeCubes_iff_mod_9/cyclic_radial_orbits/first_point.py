"""Complete list of cubic Thue equations for the numerator (-36,19,35)."""
from math import isqrt

from known_points import initial_divisors
from small_denominator_points import local_square_roots, passes_polar


def main():
    point = (-36,19,35)
    ds = initial_divisors(point, 3)
    assert len(ds) == 512
    for q,e in ((2,7), (3,9), (7,3), (13,3), (19,3)):
        allowed = local_square_roots(point,3,q,e)
        ds = [d for d in ds if d % q**e in allowed]
    assert len(ds) == 27
    # The inert prime 17 does not divide N, since it does not divide D=3.
    # The valuation argument in the note excludes v_3(d)>=5.
    ds = [d for d in ds if d % 17 and d % (3**5)]
    assert ds == [3,921,183279,2156061,40965159]
    survivors = []
    for d in ds:
        assert d % 9 != 0
        r = d//3
        # Negating both basis vectors gives a >= 0. Reversing the rotation
        # replaces b by −3a−b. Thus 2b+3a is the nonnegative square root.
        for a in range(isqrt(4*r//27)+1):
            radicand = 4*r-27*a*a
            t = isqrt(radicand)
            if t*t != radicand or (t-3*a) % 2:
                continue
            b = (t-3*a)//2
            bad = next(((p,m) for p,m in ((2,8),(3,9),(5,5))
                        if not passes_polar(point,a % m,b % m,3,p,m)), None)
            print(r, a, b, 'rejected at '+str(bad) if bad else 'Thue')
            if bad is None:
                survivors.append((a,b))
    assert survivors == [(6,-1),(126,593)]


if __name__ == '__main__':
    main()
