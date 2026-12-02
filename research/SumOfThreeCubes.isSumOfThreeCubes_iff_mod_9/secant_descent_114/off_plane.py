"""Check the six small-prime certificates used for the off-plane pole theorem."""
from itertools import combinations
from sympy import Poly, Rational, symbols, together

from check import ROWS, cubic


def primitive(poly,t):
    return Poly(together(poly).as_numer_denom()[0],t).primitive()[1]


def no_root(f,p,degree):
    assert f.degree()==degree and f.LC()%p!=0
    assert all(int(f.eval(j))%p!=0 for j in range(p))


if __name__=="__main__":
    t=symbols("t")
    x,y,z,d=tuple(cubic(r,t,1) for r in ROWS)
    for (a,b),p in zip(combinations([x,y,z],2),[13,23,23]):
        no_root(primitive((a+b).diff(t)*d-(a+b)*d.diff(t),t),p,4)

    for (a,b,c),p in zip([(-77,-17,148),(-77,148,-17),(-17,148,-77)],[11,11,19]):
        delta=a*a-b*b
        C=c*c
        S=a**3+b**3+c**3
        s=-Rational(delta,C)/t
        w=C-delta*(s*s-t*t)/(4*t)
        no_root(primitive(S*S*(s**3+3*s*t*t+4)-4*w**3,t),p,12)
    print("Verified the rational-flex and quadratic-contact exclusions for all three coordinate pairs.")

    # Use a basis of the tangent directions at infinity so the same computation
    # applies independently of the chosen affine coordinates for each pencil.
    import json
    from pathlib import Path
    from sympy import expand
    data=json.loads((Path(__file__).resolve().parent.parent/"tangent_families_114"/"certified.json").read_text())
    pts=[[55956937,-14232281,-55648340,2],[-36,19,35,3],[-6251,4045,5626,5]] + [r["P"] for r in data["families"]]
    primes=[
        [(29,13),(23,11),(13,5)],[(47,19),(13,11),(31,11)],[(43,5),(53,13),(23,5)],
        [(17,17),(11,17),(13,13)],[(67,13),(31,5),(47,13)],[(13,11),(23,11),(23,19)],
        [(31,19),(23,11),(31,11)],[(13,13),(29,5),(29,5)],[(11,5),(17,5),(11,13)],
        [(29,5),(17,17),(13,5)],[(41,5),(11,11),(11,11)],[(13,5),(31,17),(17,5)],
    ]
    for P,certificates in zip(pts,primes,strict=True):
        a,b,c,d=P
        assert a**3+b**3+c**3==114*d**3 and a*b*c*d!=0 and len({a*a,b*b,c*c})==3
        directions=[c*c*t,c*c,-a*a*t-b*b]
        f=expand(sum(v**3 for v in directions))
        g=expand(3*sum(q*v*v for q,v in zip(P,directions)))
        h=[expand(q*f-v*g) for q,v in zip(P,directions)]
        for (i,j,k),(r,sym) in zip([(0,1,2),(0,2,1),(1,2,0)],certificates,strict=True):
            v=h[i]+h[j]
            no_root(primitive(v.diff(t)*f-v*f.diff(t),t),r,4)
            delta=P[i]**2-P[j]**2
            C=P[k]**2
            S=114*d**3
            s=-Rational(delta,C)/t
            w=C-delta*(s*s-t*t)/(4*t)
            no_root(primitive(S*S*(s**3+3*s*t*t+4)-4*w**3,t),sym,12)
    print("Verified all 72 additional polynomial obstructions on twelve tangent sections.")

    P=(-77,-17,148,29)
    a,b,c,d=P
    directions=[c*c*t,c*c,-a*a*t-b*b]
    f=expand(sum(v**3 for v in directions))
    g=expand(3*sum(q*v*v for q,v in zip(P,directions)))
    h=[expand(q*f-v*g) for q,v in zip(P,directions)]
    for (i,j,k),p,q in zip([(0,1,2),(0,2,1),(1,2,0)],[13,23,23],[11,11,19],strict=True):
        n=h[i]+h[j]
        no_root(Poly(n.diff(t)*f-n*f.diff(t),t),p,4)
        e=P[i]**2-P[j]**2
        c2=P[k]**2
        s=114*d**3
        raw=16*s**2*c2**3*t**6*(-e**3-3*e*c2**2*t**4+4*c2**3*t**3)-(e*c2**2*t**4+4*c2**3*t**3-e**3)**3
        no_root(Poly(raw,t),q,12)
    print("Verified the unscaled certificates persist at all four test primes.")
