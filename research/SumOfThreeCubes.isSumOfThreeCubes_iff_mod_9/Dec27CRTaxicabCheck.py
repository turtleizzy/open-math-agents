"""Check the six initial tangent certificates in Dec27CRTaxicab.md.

The script uses exact integer arithmetic. It does not compute the large Pell
units or assume a bound on their size. Run with Python 3.8 or later.
"""

from itertools import combinations
from math import isqrt


# Each record is (W, V, B, F(V) mod 3|B|).
SEEDS = (
    ((64, 94, -1, -103),
     (16,
      25,
      7,
      -27),
     -2, 3),
    ((64, 94, -1, -103),
     (-164324909596254085,
      76003597857286859,
      1507039039270714403,
      -63),
     -2, 0),
    ((985, 1158, -297, -1354),
     (148462672100010608296048353538673244124389724688308423523852851777188021616152575964427923461766835178794443,
      -132132426063168483053258826225240789792946651138015805494330790657938112789024480161616883180754203494671954,
      375728446588645934938573783154151414972654632304234107466014366428698604513029169363164077326623724038183033,
      -351),
     6, 17),
    ((185, 207, -68, -246),
     (112801168327197462258647910425894166750095720799858652245964200585,
      -120377356383639954744568325057734398652206099444281938130954926621,
      280585933755245517960160775534739055109505430517490137079403738833,
      -43),
     6, 16),
    ((167, 177, -50, -216),
     (1827029595536925969,
      -2031406314474923237,
      5075160014502216753,
      -3),
     6, 10),
    ((552, 662, -5, -771),
     (-6129718173920359129858125686570328070121693973103142471510,
      4266514122276895508940396630055820710023786953769254818539,
      -80982741475467484631394061658313878612153975489335398444699,
      -161),
     6, 11),
)


def cubic(v):
    return sum(x**3 for x in v)


def triple(a, b, c):
    return sum(x * y * z for x, y, z in zip(a, b, c))


def cross(w, v):
    # Cross product of the first three entries of (w_i^2) and (w_i v_i).
    return tuple(
        w[j]**2 * w[k] * v[k] - w[k]**2 * w[j] * v[j]
        for j, k in ((1, 2), (2, 0), (0, 1))
    ) + (0,)


def sign(x):
    return int(x > 0) - int(x < 0)


def check_seed(w, v, B, f):
    assert cubic(w) == 0 and 0 < -w[2] < w[0] < w[1] < -w[3]
    assert 160 * (-w[2]) > -w[3] and 12 * w[1] < 11 * (-w[3])
    assert triple(w, w, v) == 0 and triple(w, v, v) == B
    assert B != 0 and cubic(v) % (3 * abs(B)) == f
    D = w[0] * w[1] * w[2] * w[3]**3
    assert 0 < D and isqrt(D)**2 < D
    u = cross(w, v)
    assert triple(w, w, u) == triple(w, v, u) == 0
    assert triple(w, u, u) == -D * B

    # No pair of coordinates can have an unbounded gcd.
    for r, s in combinations(w, 2):
        A = r**3 * s**3 * (r**3 + s**3)
        C = (s**3 - r**3)**2 * B**3
        assert A and C
        assert C % A or C // A < 0 or isqrt(C // A)**2 != C // A

    # Determine for which signs of v the fourth coordinate tends to -infinity.
    a = D * cubic(v) + 3 * triple(v, u, u)
    b = 3 * D * triple(v, v, u) + cubic(u)
    assert D * a * a != b * b
    good = set()
    for sigma in (1, -1):
        for tau in (1, -1):
            leading = sign(sigma * a) if D * a * a > b * b else sign(tau * b)
            if B * leading < 0:
                good.add(sigma * f % (3 * abs(B)))
    return {n for n in range(18) if n % (3 * abs(B)) in good}


def main():
    covered = set()
    for seed in SEEDS:
        classes = check_seed(*seed)
        print(seed[0], sorted(classes))
        covered.update(classes)
    assert covered == {n for n in range(18) if n % 9 not in (4, 5)}
    print("All fourteen admissible classes modulo 18 covered.")


if __name__ == "__main__":
    main()
