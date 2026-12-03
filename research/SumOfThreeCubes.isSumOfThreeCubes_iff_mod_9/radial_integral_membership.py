"""Decide whether an integer mark is a multiple on an explicitly given radial curve."""
from fractions import Fraction
from math import factorial, isqrt


def add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x,y = p
    xx,yy = q
    if x==xx:
        if y==-yy:
            return None
        slope=3*x*x/(2*y)
    else:
        slope=(yy-y)/(xx-x)
    u=slope*slope-x-xx
    return u,slope*(x-u)-y


def short_point(target,j,point):
    x,y,_=map(Fraction,point)
    s=x+y
    return (12*j*j*target/s, 36*j**3*target*(x-y)/s)


def xheight(point):
    x=point[0]
    return max(abs(x.numerator),x.denominator)


def integral_indices(target, point, plane, marks):
    """Return signed integer indices reaching the displayed integral marks.

    Torsion inputs are excluded. The bound uses canonical height with an explicit
    elementary error for the duplication formula, with integer-only comparisons.
    """
    if not marks:
        return []
    j,i=plane
    b=-432*j**3*target**2*(j**3+4*i**3)
    h=short_point(target,j,point)
    p=None
    for _ in range(12):
        p=add(p,h)
        if p is None:
            return []
    c_bits=(factorial(8)*(8*(1+abs(b)))**7).bit_length()
    p=h
    scale=1
    while 3*(xheight(p).bit_length()-1)<=c_bits:
        p=add(p,p)
        scale*=4
    lower=3*(xheight(p).bit_length()-1)-c_bits
    targets={short_point(target,j,mark):mark for mark in marks}
    upper=max(3*xheight(q).bit_length()+c_bits for q in targets)
    limit=isqrt(scale*upper//lower)
    p=None
    answers=[]
    for k in range(1,limit+1):
        p=add(p,h)
        for index,q in ((k,p),(-k,(p[0],-p[1]))):
            if q in targets:
                answers.append((index,targets[q]))
    return answers
