"""Exhaust all integral triples in a bounded pair-difference and coordinate range."""
import argparse
import ctypes
from math import isqrt
from pathlib import Path
import subprocess
import tempfile


PRIMES=(65521,65519)
CALLBACK=ctypes.CFUNCTYPE(None,ctypes.c_int,ctypes.c_int,ctypes.c_int)


def cube_floor(n):
    r=1 << ((n.bit_length()+2)//3)
    while True:
        s=(2*r+n//(r*r))//3
        if s>=r:return r
        r=s


def convergents(bound):
    precision=2*len(str(bound))+40
    while True:
        scale=10**precision
        low=cube_floor(4*scale**3)
        assert low**3<4*scale**3<(low+1)**3
        endpoints=[(low,scale),(low+1,scale)]
        result=[]
        pold,p=0,1
        qold,q=1,0
        while all(d for _,d in endpoints):
            terms=[a//b for a,b in endpoints]
            if terms[0]!=terms[1]:break
            c=terms[0]
            endpoints=[(b,a-c*b) for a,b in endpoints]
            pold,p=p,c*p+pold
            qold,q=q,c*q+qold
            result.append((p,q,c))
            if q>bound:return result
        precision*=2


def run(n,difference,power):
    bound=10**power
    k=2*difference*difference+(16*abs(n)+8)//9
    if not (0<=k<2**21):raise ValueError('strip coefficient exceeds fixed-point range')
    for p in PRIMES:
        assert all(p%i for i in range(2,isqrt(p)+1))
    cs=convergents(bound)
    hits=set()
    visits=survivors=0
    with tempfile.TemporaryDirectory() as folder:
        libpath=str(Path(folder)/'strip.so')
        subprocess.run(['cc','-O3','-std=c11','-shared','-fPIC',str(Path(__file__).with_name('strip.c')),'-o',libpath],check=True)
        lib=ctypes.CDLL(libpath)
        lib.setup.argtypes=[ctypes.c_int,ctypes.c_int]
        lib.interval.argtypes=[ctypes.POINTER(ctypes.c_int),ctypes.c_int,ctypes.c_int,ctypes.c_int64,CALLBACK]
        lib.interval.restype=ctypes.c_uint64
        lib.setup(n,difference)
        for j in range(len(cs)-1):
            p,q,_=cs[j]
            pp,qq=(1,0) if j==0 else cs[j-1][:2]
            _,qn,c=cs[j+1]
            if qn<=q:continue
            if c>=2**30:raise ValueError('partial quotient exceeds enumerator word range')
            row=(ctypes.c_int*8)(*(x%l for l in PRIMES for x in (p,pp,q,qq)))
            matches=[]
            @CALLBACK
            def record(a,b,sign):
                matches.append((a,b,sign))
            visits+=lib.interval(row,c+1,k,(qq<<40)//q,record)
            survivors+=len(matches)
            for a,b,sign in matches:
                s,w=a*p+b*pp,a*q+b*qq
                if s<=0 or not (q<=w<qn and w<=bound):continue
                num=4*sign*n+4*w**3-s**3
                if num<0 or num%(3*s):continue
                delta=num//(3*s)
                if delta>difference*difference:continue
                t=isqrt(delta)
                if t*t==delta and (s-t)%2==0:
                    triple=tuple(sorted((-sign*w,sign*((s+t)//2),sign*((s-t)//2))))
                    assert sum(x**3 for x in triple)==n
                    hits.add(triple)
    # s>0 and w<=0 implies 4|w|^3+s^3<=4|n|. s=0 would force n to be a cube.
    for w in range(-min(bound,cube_floor(abs(n))),1):
        for s in range(1,cube_floor(4*abs(n))+1):
            for t in range(s%2,difference+1,2):
                for sign in (-1,1):
                    if s**3+3*s*t*t-4*w**3!=4*sign*n:continue
                    hits.add(tuple(sorted((-sign*w,sign*((s+t)//2),sign*((s-t)//2)))))
    return sorted(hits),len(cs)-1,visits,survivors


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('n',type=int);ap.add_argument('difference',type=int);ap.add_argument('power',type=int)
    args=ap.parse_args()
    assert args.n and cube_floor(abs(args.n))**3!=abs(args.n)
    print(run(args.n,args.difference,args.power),flush=True)
