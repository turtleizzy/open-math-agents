"""Certify the exact least reduced denominator on the specified tangent plane."""
from math import prod
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import sympy as sp

from check import FIELD, HERE, PRIMES, chart, character, lattices, polynomial


def enumerate_ideals(data):
    bases = data["bases"]
    def element(b):
        den, coeff = b
        return f"Mod({polynomial(coeff)}/{den},g)"
    def matrix(factors):
        return "Mat(["+";".join(f"{element(bases[i])},{e}" for i,e in factors)+"])"
    lines = [
        "g="+polynomial(FIELD)+"; nf=nfinit(g);",
        'if(!polisirreducible(g)||#nfcertify(nf)!=0||nf.sign!=[1,1],error("field"));',
        (HERE.parent/"tangent_plane_114_exact"/"factorizations.gp").read_text(),
        "rt="+element(data["theta"])+";",
        'if(143425*rt^3-586122*rt^2+456452*rt-238800!=0,error("root"));',
        f'verify(nf,{matrix(data["unit"])},1);',
        "gen=List(); fracI0=idealadd(nf,1,rt);listput(gen,fracI0);",
    ]
    latt = list(lattices())
    for p in PRIMES:
        # The basis determinant and all projective congruences are checked by lattices().
        _,v,w,_ = next(row for row in latt if row[0]==p)
        x1,y1=v
        x2,y2=w
        lines.append(f'listput(gen,idealdiv(nf,idealadd(nf,({x1})-({y1})*rt,({x2})-({y2})*rt),fracI0));')
    lines.append("pm=Map();")
    for i,(p,j) in sorted(data["primes"].items(),key=lambda t:int(t[0])):
        assert sp.isprime(p)
        lines.append(f'pr=idealprimedec(nf,{p})[{j}]; mapput(pm,pr,{i}); listput(gen,pr);')
        lines.append(f'if(#gen!={i}||pr.p^pr.f>28,error("bad factor base"));')
    for i,fact in data["powers"].items():
        lines.append(f'verify(nf,{matrix(fact)},idealpow(nf,gen[{i}],42));')
    assert set(data["powers"]) == {str(i) for i in range(1,10+len(data["primes"]))}
    lines.append("positive=Map();")
    for key,c in data["principal"].items():
        lines.append(f'mapput(positive,"{key}",{matrix(c["gen"])});')
    lines.append("idealsByNorm=ideallist(nf,28,4);")
    lines.append('''auditD(k,den,fracI) = {
      my(nn=k*den/(143425*idealnorm(nf,fracI)),js,fact,primeidx,xx,key,seq);
      if(denominator(nn)!=1 || nn<1 || nn>28,error("norm outside enumeration"));
      js=idealsByNorm[nn];
      for(j=1,#js,
        fact=idealfactor(nf,js[j]);
        seq=vector(matsize(fact)[1],m,[mapget(pm,fact[m,1]),fact[m,2]]);
        key=Str(den,":",k,":",j);
        if(mapisdefined(positive,key,&xx),verify(nf,xx,idealmul(nf,fracI,js[j])));
        print("ideal ",key," ",seq);
      );
    };''')
    for k,v,w,local in latt:
        denoms=[d for d in range(1,29) if all(d%m in vals for m,vals in local)]
        if not denoms: continue
        lines.append(f'fracI=idealadd(nf,({v[0]})-({v[1]})*rt,({w[0]})-({w[1]})*rt); splitI=fracI0;')
        for i,p in enumerate(PRIMES,2):
            if k%p==0: lines.append(f'splitI=idealmul(nf,splitI,gen[{i}]);')
        lines.append('if(idealhnf(nf,fracI)!=idealhnf(nf,splitI),error("lattice decomposition"));')
        lines.extend(f"auditD({k},{d},fracI);" for d in denoms)
    lines.append('print("Exhausted ideal lists");')
    with TemporaryDirectory() as tmp:
        source=Path(tmp,"verify.gp")
        source.write_text("\n".join(lines))
        run=subprocess.run([os.environ.get("GP","gp"),"-fq","-s","128M",str(source)],
                           text=True,capture_output=True,check=True)
    if run.stderr.strip() or "Exhausted ideal lists" not in run.stdout:
        raise ValueError(run.stderr+"\n"+run.stdout[-3000:])
    return {key:json.loads(val) for line in run.stdout.splitlines() if line.startswith("ideal ")
            for _,key,val in [line.split(" ",2)]}


def residue(factors,base,p,r):
    result=1
    for i,e in factors:
        den,(a,b,c)=base[i]
        val=(a+b*r+c*r*r)*pow(den,-1,p)%p
        assert val
        result=result*pow(val,e%(p-1),p)%p
    return result


def prove_minimum():
    chart()
    data=json.loads((HERE/"p29_minimum.json").read_text())
    ideals=enumerate_ideals(data)
    x=sp.Symbol("x")
    disc=int(sp.discriminant(sum(c*x**i for i,c in enumerate(FIELD)),x))
    def legit(p,r):
        return sp.isprime(p) and disc%p and sum(c*r**i for i,c in enumerate(FIELD))%p==0
    def sat(ell,p,r):
        assert sp.isprime(ell) and legit(p,r) and (p-1)%ell==0 and pow(-1,(p-1)//ell,p)==1
        assert character(data["unit"],data["bases"],p,r,ell)!=1
    saturation={int(l) for l in data["saturation"]}
    for l,(p,r) in data["saturation"].items(): sat(int(l),p,r)
    tables={}
    for l,places in data["kummer"].items():
        ell=int(l)
        assert sp.isprime(ell) and 42%ell==0
        rows=[]
        for p,r in places:
            assert legit(p,r) and (p-1)%ell==0 and pow(-1,(p-1)//ell,p)==1
            e=character(data["unit"],data["bases"],p,r,ell)
            coeff={int(i):character(f,data["bases"],p,r,ell) for i,f in data["powers"].items()}
            rows.append((p,e,coeff))
        assert any(e!=1 for _,e,_ in rows)
        tables[ell]=rows
    assert set(data["principal"])<=set(ideals)
    for key,jfact in ideals.items():
        _,k,_=map(int,key.split(":"))
        if cert:=data["principal"].get(key):
            p=cert["p"]
            rr=[r for r in range(p) if legit(p,r)]
            assert len(rr)==3 and set(sp.factorint(p-1))<=saturation
            e=[residue(data["unit"],data["bases"],p,r) for r in rr]
            beta=[residue(cert["gen"],data["bases"],p,r) for r in rr]
            den,(a,b,c)=data["theta"]
            theta=[(a+b*r+c*r*r)*pow(den,-1,p)%p for r in rr]
            assert len(set(theta))==3
            cc=[theta[2]-theta[1],theta[0]-theta[2],theta[1]-theta[0]]
            assert all(sum(c*b*pow(ee,j,p) for c,b,ee in zip(cc,beta,e))%p!=0 for j in range(p-1))
        else:
            factors=[[1,1]]+[[i,1] for i,p in enumerate(PRIMES,2) if k%p==0]+jfact
            def obstructs(ell,rows):
                exponents=set(range(ell))
                for p,e,cc in rows:
                    val=prod(pow(cc[i],j,p) for i,j in factors)%p
                    exponents={j for j in exponents if pow(e,j,p)==val}
                return not exponents
            assert any(obstructs(ell,rows) for ell,rows in tables.items()),key
    assert len(ideals)==1738 and len(data["principal"])==41
    assert (-77)**3+(-17)**3+148**3==114*29**3 and (-77)%29!=0 and sp.isprime(29)
    print("Excluded all denominators 1 through 28 on the P29 plane. The node has exact denominator 29.")


if __name__=="__main__":
    prove_minimum()
