"""Bounded binary Thue search on saturated radial planes, with exact root brackets."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import json
from math import gcd
from pathlib import Path

from planes import all_planes

TARGET = 114


def form(f, x, y):
    a,b,c,d = f
    return ((a*x+3*b*y)*x+3*c*y*y)*x+d*y**3


def derivative_third(f, x, y):
    a,b,c,_ = f
    return (a*x+2*b*y)*x+c*y*y


def nearby_root(f, lo, hi, scale):
    """Bracket a root in two consecutive multiples of 1/scale."""
    u, v = lo, hi
    sign = 1 if form(f,u,scale) <= 0 else -1
    assert sign*form(f,u,scale) <= 0 <= sign*form(f,v,scale)
    x = (u+v)//2
    while v-u>1:
        fx = form(f,x,scale)
        if fx == 0:
            return x
        if sign*fx<0:
            u=x
        else:
            v=x
        if v-u<=1:
            break
        dx=3*derivative_third(f,x,scale)
        proposal=x-fx//dx if dx else u
        x=proposal if u<proposal<v else (u+v)//2
    assert sign*form(f,u,scale) <= 0 <= sign*form(f,u+1,scale)
    return u


def convergents(x, y, limit):
    h0,h1,k0,k1=0,1,1,0
    while y:
        part,rem=divmod(x,y)
        h,k=part*h1+h0,part*k1+k0
        if k>limit:
            break
        yield h,k
        h0,h1,k0,k1=h1,h,k1,k
        x,y=y,rem


def chart(f, limit):
    scale=1 << max(32,(4*limit**2).bit_length())
    small_cap=1000
    found=set()
    examined_roots=set()
    pending=[(-1,1),(0,1)]
    unresolved=[]
    def check(x,y):
        if abs(x)<=y and abs(form(f,x,y))==TARGET:
            assert gcd(x,y)==1
            found.add((x,y))
    def direct(n,q,bound):
        for y in range(1,min(bound,limit)+1):
            for x in range(-((-n*y)//q),((n+1)*y)//q+1):
                check(x,y)
    while pending:
        n,q=pending.pop()
        l,r=form(f,n,q),form(f,n+1,q)
        controls=(l,l+derivative_third(f,n,q),r-derivative_third(f,n+1,q),r)
        floor=max(min(controls),-max(controls))
        # Bernstein coefficients bound the polynomial everywhere on the cell.
        if floor>TARGET*q**3:
            continue
        if floor>0 and floor*(small_cap+1)**3>TARGET*q**3:
            upper=1
            while floor*upper**3<=TARGET*q**3:
                upper*=2
            direct(n,q,min(small_cap,upper-1))
            continue
        left,right=n-1,n+2
        a,b,c,_=f
        deriv=(derivative_third(f,left,q),a*left*right+b*(left+right)*q+c*q*q,
               derivative_third(f,right,q))
        slope=3*max(min(deriv),-max(deriv))
        if slope>0 and form(f,left,q)*form(f,right,q)<=0:
            threshold=4*TARGET*q*q//slope+1
            if threshold<=small_cap+1:
                if threshold>1:
                    direct(n,q,threshold-1)
                resolution=max(scale,q)
                assert resolution%q==0
                root=nearby_root(f,left*(resolution//q),right*(resolution//q),resolution)
                if (root,resolution) not in examined_roots:
                    examined_roots.add((root,resolution))
                    for x,y in convergents(root,resolution,limit):
                        check(x,y)
                continue
        if q>=1<<128:
            unresolved.append((n,q))
            continue
        pending.extend(((2*n,2*q),(2*n+1,2*q)))
    return found,unresolved


def search_plane(args):
    serial,plane,limit=args
    candidates=set()
    missing=0
    for swapped,f in ((False,plane.form),(True,tuple(reversed(plane.form)))):
        found,gaps=chart(f,limit)
        missing+=len(gaps)
        for x,y in found:
            t,u=(y,x) if swapped else (x,y)
            triple=tuple(t*a+u*b for a,b in zip(*plane.basis))
            total=sum(v**3 for v in triple)
            assert abs(total)==TARGET
            candidates.add(triple if total==TARGET else tuple(-v for v in triple))
    return serial,sorted(candidates),missing


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--digits',type=int,default=100)
    parser.add_argument('--workers',type=int,default=1)
    parser.add_argument('--first',type=int,default=0)
    parser.add_argument('--last',type=int,default=46176)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    if args.digits<0 or args.workers<1 or not 0<=args.first<args.last<=46176:
        parser.error('Invalid scale, worker count or plane interval.')
    B=10**args.digits
    jobs=((i,plane,B) for i,(_,plane) in enumerate(all_planes()) if args.first<=i<args.last)
    covered=0
    gaps={}
    solutions=[]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        for serial,triples,missing in pool.map(search_plane,jobs,chunksize=32):
            covered+=1
            if missing:
                gaps[serial]=missing
            if triples:
                solutions.append((serial,triples))
                print('SOLUTION',serial,triples,flush=True)
            if covered%2000==0:
                print('planes',covered,'unresolved',len(gaps),flush=True)
    assert covered==args.last-args.first
    result=dict(first=args.first,last=args.last,scale_digits=args.digits,planes=covered,
                unresolved_planes=gaps,solutions=solutions)
    args.output.write_text(json.dumps(result,indent=2)+'\n')
    print('finished',covered,'unresolved',len(gaps),'solutions',len(solutions),flush=True)


if __name__=='__main__':
    main()
