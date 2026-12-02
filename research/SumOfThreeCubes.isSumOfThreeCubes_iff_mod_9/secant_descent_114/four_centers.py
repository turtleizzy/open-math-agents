"""Check the four chord centers, uniform shrink estimates and a 428-digit prime example."""
from math import gcd
from pathlib import Path
import os
import subprocess
from tempfile import TemporaryDirectory

import sympy as sp

from check import ROWS, K, cubic

HERE=Path(__file__).resolve().parent
N=sp.Matrix([[46506,-43278],[-43278,54046]])
A=sp.Matrix([[21639,-27023],[23253,-21639]])
G,H=sp.eye(2)+A,sp.eye(2)-A
J=sp.Matrix([[23905453,6592420],[43957878,-23905453]])
ELL=160119499
CENTERS={
    "G4":(1795422839479908018,334159626312192385),
    "G5":(29819363818831874873629,34517752973030457931154),
    "H4":(1793932535587794362,332434943343238057),
    "H5":(29837310596155547979369,34521085945961997222220),
}


def primitive(v):
    a=[int(n) for n in v]
    d=gcd(*a)
    assert d
    return tuple(x//d for x in a)


def surface(v):
    return sum(x**3 for x in v[:3])==114*v[3]**3


def point(w):
    return primitive([cubic(r,*w) for r in ROWS])


def chord(v,w):
    a=sum(v[i]**2*w[i] for i in range(3))-114*v[3]**2*w[3]
    b=sum(v[i]*w[i]**2 for i in range(3))-114*v[3]*w[3]**2
    return primitive([b*x-a*y for x,y in zip(v,w)])


def equivalent(v,w):
    return v==w or v==tuple(-x for x in w)


def good(w):
    return not (w[1] and min(3*w[1],4*w[1])<w[0]<max(3*w[1],4*w[1]))


def check():
    assert A*A==-160119498*sp.eye(2)
    assert G*H==ELL*sp.eye(2) and G.det()==ELL
    assert all(ELL%p for p in sp.primerange(2,sp.integer_nthroot(ELL,2)[0]+1))
    assert J*A==-A*J and gcd(int(J.det()),ELL)==1
    assert G.T*N*G==ELL*N and H.T*N*H==ELL*N and J.T*N*J==abs(J.det())*N
    assert (N-2000*sp.eye(2))[0,0]>0 and (N-2000*sp.eye(2)).det()>0
    assert sum(abs(n) for n in list(N))<200000
    assert K==79043568365494784314 and 16*(2000*K*1000)**2*abs(J.det())**3<ELL**12
    x=sp.symbols("x")
    F=lambda u,v:cubic(ROWS[-1],u,v)
    assert sum(abs(w) for w in ROWS[-1])<2000000
    for u,v,sign,big in [(-x,1,-1,x),(-x,1,-1,1),(x,x+1,-1,x+1),
                         (3*x+1,x+1,-1,3*x+1),(4+x,1,1,4+x)]:
        assert min(sp.Poly(sign*F(u,v)-1000*big**3,x).all_coeffs())>=0
    for y in (3,4):
        u,v=G*sp.Matrix([y,1]);assert 0<u<v
    node=23253*x*x-43278*x+27023
    assert int(sp.resultant(node,F(x,1),x))%ELL
    assert F(1,0)%41 and all(F(i,1)%41 for i in range(41))
    assert gcd(F(1,0),F(1,2))==1
    ca,cb,cc,cd=298595113305,-129661802868,-105682373987,347377657950
    m1=sp.Matrix([[-cb,-cc],[ca,cb]]);m0=sp.Matrix([[-cc,-cd],[cb,cc]])
    rules={}
    for label,(u,v) in CENTERS.items():
        j=int(label[1]);M=(G if label[0]=="G" else H)**j*J
        assert primitive(M)==primitive(u*m1+v*m0) or primitive(M)==tuple(-n for n in primitive(u*m1+v*m0))
        rules[label]=M
    w=(-7,9)
    seed=point(w);assert abs(seed[-1])==740568061
    ds=[abs(seed[-1])]
    for label in "H4 G4 H4 G4 H4 G4 H5 G5".split():
        v=primitive(rules[label]*sp.Matrix(w));q=point(CENTERS[label])
        assert good(v) and equivalent(chord(q,point(w)),point(v))
        assert not equivalent(point(w),q) and not equivalent(point(v),q)
        ds.append(abs(point(v)[-1]));assert ds[-1]>4*ds[-2]
        w=v
    endpoint=(55956937,-14232281,-55648340,2);node_point=(-77,-17,148,29)
    assert surface(endpoint) and surface(node_point)
    assert equivalent(chord(node_point,seed),node_point)
    for r in (seed,node_point):
        center=chord(r,endpoint)
        assert center[-1] and not equivalent(center,r) and not equivalent(center,endpoint)
        assert equivalent(chord(r,center),endpoint)
    big=ds[-1];assert len(str(big))==428
    gp=os.environ.get("GP","gp")
    cert=(HERE/"four_centers_prime.cert").read_text().strip()
    assert cert.startswith("[["+str(big)+",")
    with TemporaryDirectory() as wd:
        pg=Path(wd)/"verify.gp"
        pg.write_text("default(parisizemax,500000000);\nC="+cert+";\nprint(primecertisvalid(C));\nquit\n")
        result=subprocess.run([gp,"-q","-f",str(pg)],text=True,capture_output=True,timeout=60,check=True)
        assert result.stdout.strip()=="1",result
    print("Verified four fixed centers and the certified nine-step ordinary descent to denominator two.")
    print("Decimal digits of the decreasing denominators:",[len(str(n)) for n in ds[::-1]+[2]])


if __name__=="__main__":
    check()
