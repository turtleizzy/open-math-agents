"""Saturated integral planes giving a denominator-two partner in direction (16,21,-25)."""
from math import gcd
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'cyclic_radial_orbits'))
from verify import extended_gcd,basis,cubic,dot,value
from sympy import factorint


def reduce_lattice(v,w):
    while True:
        if dot(w,w)<dot(v,v): v,w=w,v
        q=(2*dot(v,w)+dot(v,v))//(2*dot(v,v))
        if not q:return v,w
        w=tuple(y-q*x for x,y in zip(v,w))


def ruling(m,n):
    # Each equation is A.U + a h = 0.
    A=(16*n,4*m,-20*n);a=189*n+15*m
    B=(16*m,-84*n,20*m);b=-61*m-567*n
    normal=tuple(b*x-a*y for x,y in zip(A,B))
    g=gcd(*normal)
    if not g:return
    normal=tuple(x//g for x in normal)
    if normal[:2]==(0,0):v,w=(1,0,0),(0,1,0)
    else:v,w=basis(*normal)
    if not a:A,a=B,b
    av,bv=-dot(A,v),-dot(A,w)
    g=gcd(av,bv,a);av,bv,a=av//g,bv//g,a//g
    if not av and not bv:return
    g,s,t=extended_gcd(av,bv)
    assert gcd(g,a)==1
    first=tuple((bv*x-av*y)//g for x,y in zip(v,w))+(0,)
    second=tuple(a*(s*x+t*y) for x,y in zip(v,w))+(g,)
    first,second=reduce_lattice(first,second)
    assert all(dot(B,vv[:3])+b*vv[3]==0 for vv in (first,second))
    f=cubic(first[:3],second[:3]);content=gcd(*f)
    return first,second,f,content


def active(v,w,f,d):
    if 114%d or not ((v[3]|w[3])&1):return False
    f=tuple(c//d for c in f);target=114//d
    a,b,c,e=f
    hessian=gcd(b*b-3*a*c,b*c-9*a*e,c*c-3*b*e)
    for prime in factorint(abs(hessian)):
        if prime<5:continue
        unit=a if a%prime else e
        if unit%prime==0:continue
        if target%prime and prime%3==1 and pow(target*pow(unit,-1,prime)%prime,(prime-1)//3,prime)!=1:return False
    for mod in (8,27,7,19,13,31):
        ok=False
        for x in range(mod):
            for y in range(mod):
                if gcd(x,y,mod)!=1:continue
                if mod==8 and not ((v[3]*x+w[3]*y)&1): continue
                if value(f,x,y)%mod==target%mod:
                    ok=True;break
            if ok:break
        if not ok:return False
    return True


def rows(height):
    retained=[];total=0
    for n in range(1,height+1):
        for m in range(-height,height+1):
            if not m or gcd(m,n)!=1:continue
            o=ruling(m,n)
            if o is None:continue
            v,w,f,d=o;total+=1
            if active(v,w,f,d):retained.append((m,n,v,w,f,d))
    return total,retained


if __name__=='__main__':
    total,r=rows(int(sys.argv[1]));print('oriented rulings',total,'retained',len(r))
    for row in sorted(r,key=lambda row:max(abs(c//row[-1]) for c in row[-2]))[:15]:print(row)
