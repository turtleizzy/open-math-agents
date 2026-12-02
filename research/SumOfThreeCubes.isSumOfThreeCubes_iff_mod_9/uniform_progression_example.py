"""Compute the n=6, residue 4 modulo 63 example by the two-endpoint construction."""
from math import gcd
from pathlib import Path
from ast import literal_eval
import re

from three_adic_splice_certificate import evaluate, unit_part

source = Path(__file__).with_name("SeedCoefficients.lean").read_text()
rows = literal_eval(re.search(r"def family6\b.*?\n  !(\[.*?\]\])\n", source, re.DOTALL)[1])


def seed(t):
    return tuple(evaluate(row, 6*t**3)*(t if i==3 else 1) for i,row in enumerate(rows))


def polar(p, q):
    return sum(p[i]**2 * q[i] for i in range(3))-6*p[3]**2*q[3]


def chord(p, q):
    a, b = polar(q,p), polar(p,q)
    return tuple(a*x-b*y for x,y in zip(p,q))


def swap(q):
    return q[0],q[2],q[1],q[3]


def first(t):
    return chord(seed(t),swap(seed(-t)))


def second(t):
    k = 18*t**3
    h = 1-k+k*k
    return swap(((1+k)*h,3*k-1-k**3,3*k*(1-k),3*t*h))


def family(t):
    return chord(first(t),second(1-t))


def run():
    b = family(0)[3] // second(1)[3]
    first_factor = abs(unit_part(b))
    content_at_one = gcd(*family(1))
    second_factor = content_at_one // unit_part(content_at_one)
    modulus0 = first_factor * 14
    modulus1 = second_factor * 81 * 307  # H(1)=1−18+18²
    assert gcd(modulus0,modulus1)==1
    t = modulus0 * (pow(modulus0,-1,modulus1)+modulus1)
    w = family(t)
    scale = first_factor*second_factor
    assert gcd(*w)==scale
    p = tuple(z//scale for z in w)
    assert polar(p,p)==0
    assert gcd(*p[:3])==1 and all(gcd(p[3],x)==1 for x in p[:3])
    assert tuple(z%378 for z in p)==(233,269,146,361)
    direction = -p[1]**2-p[2]**2, p[0]**2, p[0]**2, 0
    assert polar(p,direction)==0
    raw_denominator = p[3]*sum(z**3 for z in direction)
    assert raw_denominator%378==201 and raw_denominator//3%63==4
    print(f"n=6, modulus=63, global content={scale}, center height in bits={max(abs(z).bit_length() for z in p)}")
    print("The normalized tangent denominator is 67 modulo 126.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without the optimization flag to check the assertions.")
    run()
