"""Generate smooth rank-jump fiber candidates from an independent odd-denominator point."""
from pathlib import Path
from itertools import permutations
from math import gcd
import json
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/"secant_descent_114"))
from check import ROWS,cubic

P=(55956937,-14232281,-55648340)


def candidates(height):
    data=json.loads((HERE.parent/"tangent_families_114"/"certified.json").read_text())
    points={tuple(f["P"]) for f in data["families"]}
    points.update({(-36,19,35,3),(-2555,-1026,2609,3),(-77,-17,148,29)})
    for u in range(-height,height+1):
        for v in range(height+1):
            if gcd(u,v)!=1:continue
            r=[cubic(f,u,v) for f in ROWS]
            g=gcd(*r)
            r=tuple(k//g for k in r)
            if r[-1]%2:points.add(r)
    planes={}
    for pt in sorted(points):
        for xyz in set(permutations(pt[:3])):
            if not pt[-1]%2:continue
            assert sum(x**3 for x in xyz)==114*pt[-1]**3
            for i,A in enumerate(P):
                s0=sum(P)-A
                x=xyz[i];ss=sum(xyz)-x;dd=pt[-1]
                a=2*x-dd*A;b=dd*s0-2*ss;c=x*s0-A*ss
                g=gcd(a,b,c)
                if not g or not b:continue
                if b<0:g=-g
                a,b,c=a//g,b//g,c//g
                assert a*s0+b*A==2*c and a*ss+b*x==dd*c
                assert b%2 and c%2==0
                planes[(i+1,a,b,c)]=(ss,dd)
    return planes


if __name__=="__main__":
    print(str([list(q)+list(v) for q,v in sorted(candidates(int(sys.argv[1])).items())]).replace(" ",""))
