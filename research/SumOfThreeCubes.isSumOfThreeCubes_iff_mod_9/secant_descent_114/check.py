"""Verify the exact chord model and the integral-point obstruction on the P29 plane."""
from itertools import combinations
from math import gcd, prod
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.ntheory.modular import crt

HERE = Path(__file__).resolve().parent
ROWS = [
    [813905, -1945452, 2555262, -851278],
    [-650167, 635448, 492282, -745250],
    [416042, -2047248, 1299738, -804972],
    [143425, -586122, 456452, -238800],
]
PRIMES = [2, 19, 47, 71, 131, 4909, 24709, 39229]
K = prod(PRIMES)
FIELD = [-94884494877500, 4407278594, -1, 1]


def cubic(form, u, v):
    a, b, c, d = form
    return ((a*u+b*v)*u+c*v*v)*u+d*v**3


def chart():
    u, v = sp.symbols("u v")
    h = [cubic(row, u, v) for row in ROWS]
    node = 23253*u*u-43278*u*v+27023*v*v
    assert sp.discriminant(node.subs(v, 1), u) < 0
    directions = [745*u-797*v, -353*u-475*v, -197*u+222*v]
    assert 745*(-475)-(-797)*(-353) != 0
    for f, a, direction in zip(h, [-77, -17, 148], directions):
        assert sp.expand(29*f-a*h[3]-2*node*direction) == 0
    assert sp.expand(sum(f**3 for f in h[:3])-114*h[3]**3) == 0
    assert sp.expand(sum(a*f for a,f in zip([5929,289,21904,-114*29**2],h))) == 0
    assert cubic(ROWS[-1], 1, 0) % 41 and all(cubic(ROWS[-1], r, 1) % 41 for r in range(41))
    assert gcd(cubic(ROWS[-1], 1, 0), cubic(ROWS[-1], 1, 2)) == 1
    a = sp.Matrix([[0]*j+r+[0]*(1-j) for r in ROWS for j in range(2)])
    snf = smith_normal_form(a, domain=sp.ZZ)
    assert [abs(snf[i,i]) for i in range(5)] == [1,1,2,38,K]
    assert all(sp.isprime(p) for p in PRIMES)

    x, y, z = sp.symbols("x y z")
    matrix = sp.Matrix([ROWS[i] for i in [0,1,3]])
    def point(t):
        return matrix*sp.Matrix([t**3,t**2,t,1])
    a,b,c,d = 298595113305,-129661802868,-105682373987,347377657950
    rule = a*x*y*z+b*(x*y+y*z+z*x)+c*(x+y+z)+d
    collinear = sp.Matrix.hstack(point(x),point(y),point(z)).det()
    assert sp.expand(collinear+1664704*(x-y)*(y-z)*(z-x)*rule) == 0
    q = sp.Rational(70,13)
    gp = (23905453*x+6592420)/(43957878*x-23905453)
    assert sp.cancel(rule.subs({y:q,z:gp})) == 0
    assert sp.rem((a*x+b)*(c*x+d)-(b*x+c)**2, node.subs({u:x,v:1}), x) == 0
    assert sp.discriminant(h[3].subs(v,1),u) < 0


def changed(f, v, w):
    a,d = cubic(f,*v),cubic(f,*w)
    p = cubic(f,v[0]+w[0],v[1]+w[1])-a-d
    m = cubic(f,v[0]-w[0],v[1]-w[1])-a+d
    assert (p+m)%2 == 0
    return [a,(p-m)//2,(p+m)//2,d]


def allowed(f,p,m):
    vals = {cubic(f,r,1)%m for r in range(m)} | {cubic(f,1,r)%m for r in range(0,m,p)}
    return {v*j**3%m for v in vals for j in range(m) if j%p}


def lattices():
    roots = {}
    for p in PRIMES:
        assert any(r[0]%p for r in ROWS)
        rr = [t for t in range(p) if all(cubic(r,t,1)%p == 0 for r in ROWS)]
        assert len(rr) == 1
        roots[p] = rr[0]
    for size in range(9):
        for pp in combinations(PRIMES,size):
            k = prod(pp)
            a = int(crt(pp,[roots[p] for p in pp])[0]) if pp else 0
            lattice = sp.Matrix([[k,0],[a,1]]).lll()
            v,w = [tuple(map(int,row)) for row in lattice.tolist()]
            assert abs(v[0]*w[1]-v[1]*w[0]) == k
            assert all((s-roots[p]*t)%p == 0 for p in pp for s,t in [v,w])
            coefficients = changed(ROWS[-1],v,w)
            assert all(c%k == 0 for c in coefficients)
            f = [c//k for c in coefficients]
            local = [(m,allowed(f,p,m)) for p,m in [(2,8),(3,9),(7,7),(19,19),(29,29)]]
            yield k, v, w, local


def remaining():
    return {k:(v,w) for k,v,w,local in lattices() if all(1 in vals for _,vals in local)}


def polynomial(c, variable="y"):
    return "("+"+".join(f"({a})*{variable}^{i}" for i,a in enumerate(c))+")"


def character(factors, bases, p, r, ell):
    residue = 1
    for i,e in factors:
        den,(a,b,c) = bases[i]
        val = (a+b*r+c*r*r)*pow(den,-1,p)%p
        assert val
        residue = residue*pow(val,e%(p-1),p)%p
    return pow(residue,(p-1)//ell,p)


def ideal_checks(data, rows):
    bases = data["bases"]
    def elt(row):
        return f"Mod({polynomial(row[1])}/{row[0]},g)"
    def matrix(factors):
        return "["+";".join(f"{elt(bases[i])},{e}" for i,e in factors)+"]"
    lines = [
        "g="+polynomial(FIELD)+"; nf=nfinit(g);",
        'if(!polisirreducible(g)||#nfcertify(nf)!=0||nf.sign!=[1,1],error("cubic field"));',
        (HERE.parent/"tangent_plane_114_exact"/"factorizations.gp").read_text(),
        "rt="+elt(data["theta"])+";",
        'if(143425*rt^3-586122*rt^2+456452*rt-238800!=0,error("root"));',
        f'verify(nf,{matrix(data["unit"])},1);',
    ]
    disc = int(sp.discriminant(sum(c*sp.Symbol("x")**i for i,c in enumerate(FIELD)),sp.Symbol("x")))
    for k,(v,w) in rows.items():
        cert = data["candidates"][str(k)]
        lines += [
            f'fracI=idealadd(nf,({v[0]})-({v[1]})*rt,({w[0]})-({w[1]})*rt);',
            f'if(idealnorm(nf,fracI)!={k}/143425,error("ideal norm"));',
            f'verify(nf,{matrix(cert["gen"])},idealpow(nf,fracI,42));',
        ]
        ell = cert["ell"]
        assert sp.isprime(ell) and 42%ell == 0
        classes = set(range(ell))
        nonpower = False
        for p,r in cert["places"]:
            assert sp.isprime(p) and (p-1)%ell == 0 and disc%p
            assert sum(c*r**i for i,c in enumerate(FIELD))%p == 0
            assert pow(-1,(p-1)//ell,p) == 1
            u = character(data["unit"],bases,p,r,ell)
            b = character(cert["gen"],bases,p,r,ell)
            nonpower |= u != 1
            classes &= {j for j in classes if pow(u,j,p) == b}
        assert nonpower and not classes
    lines += ['print("All ideal certificates passed");']
    with TemporaryDirectory() as tmp:
        f = Path(tmp,"check.gp")
        f.write_text("\n".join(lines))
        result = subprocess.run([os.environ.get("GP","gp"),"-fq","-s","128M",str(f)],
                                capture_output=True,text=True,check=True)
    if result.stderr.strip() or "All ideal certificates passed" not in result.stdout:
        raise ValueError(result.stderr+"\n"+result.stdout)


if __name__ == "__main__":
    chart()
    rows = remaining()
    data = json.loads((HERE/"p29_integral.json").read_text())
    assert len(rows) == 8 and set(rows) == {int(k) for k in data["candidates"]}
    ideal_checks(data,rows)
    print("Verified the chord involution, primitivity bound and eight unconditional nonprincipality certificates.")
