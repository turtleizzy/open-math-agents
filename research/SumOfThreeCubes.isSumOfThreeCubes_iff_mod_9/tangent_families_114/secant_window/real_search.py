"""Exact archimedean and local-lattice enumeration on a secant sextic."""
import math
from fractions import Fraction
from math import comb,gcd,isqrt

def ev(f,x,y=1):
    v=f[-1];power=y
    for coeff in f[-2::-1]:
        v=v*x+coeff*power
        power*=y
    return v

def nthroot(a,n):
    if a<2:return a
    z=1 << ((a.bit_length()+n-1)//n)
    while True:
        t=((n-1)*z+a//z**(n-1))//n
        if t>=z:return z
        z=t

def controls(f,n,q,width):
    degree=len(f)-1; L=math.lcm(*[comb(degree,j) for j in range(degree+1)])
    coeff=[width**i * sum(c*comb(j,i)*n**(j-i)*q**(degree-j)
                           for j,c in enumerate(f) if j>=i) for i in range(degree+1)]
    points=[sum(coeff[j]*comb(i,j)*(L//comb(degree,j)) for j in range(i+1)) for i in range(degree+1)]
    return Fraction(max(min(points),-max(points)),L*q**degree)

def root_floor(f,l,r,q,scale):
    assert scale%q==0
    u,v=l*(scale//q),r*(scale//q);sign=1 if ev(f,u,scale)<0 else -1
    assert sign*ev(f,u,scale)<0<sign*ev(f,v,scale)
    df=[i*f[i] for i in range(1,len(f))];t=(u+v)//2
    while v-u>1:
        h=ev(f,t,scale)
        assert h
        if sign*h<0:u=t
        else:v=t
        if v-u<=1:break
        g=ev(df,t,scale);prop=t-h//g if g else u
        t=prop if u<prop<v else (u+v)//2
    return u

def chart_constants(f,scale):
    df=[i*f[i] for i in range(1,len(f))]
    floor=None;root_slope={}
    size=max(map(abs,f));pending=[(-1,1),(0,1)]
    while pending:
        n,q=pending.pop()
        low=controls(f,n,q,1)
        if low>size//150:
            floor=low if floor is None else min(floor,low);continue
        s=controls(df,n-1,q,3)
        if s>0 and ev(f,n-1,q)*ev(f,n+2,q)<0:
            a=root_floor(f,n-1,n+2,q,scale)
            root_slope[a]=min(s,root_slope.get(a,s));continue
        if low>0 and q>=32:
            floor=low if floor is None else min(floor,low);continue
        assert q<2**90
        pending.extend([(2*n,2*q),(2*n+1,2*q)])
    return floor,root_slope

def gauss(U,V):
    while True:
        a=sum(x*x for x in U);b=sum(x*x for x in V)
        if b<a: U,V,a,b=V,U,b,a
        k=(2*(U[0]*V[0]+U[1]*V[1])+a)//(2*a)
        if k==0:return U,V
        V=(V[0]-k*U[0], V[1]-k*U[1])

def insert(U,V,chart,res,p,h):
    m=p**h
    u,v=(U[0]-res*U[1],V[0]-res*V[1]) if chart==0 else (U[1]-res*U[0],V[1]-res*V[0])
    if u%p==0: U,V,u,v=V,U,v,u
    assert u%p
    v=(-v*pow(u,-1,m))%m
    return gauss((m*U[0],m*U[1]),(v*U[0]+V[0],v*U[1]+V[1]))

def determinant(U,V):return abs(U[0]*V[1]-U[1]*V[0])

def hnf(U,V):
    c=gcd(U[1],V[1]); a=determinant(U,V)//c
    if V[1]==0: b=U[0]*(1 if U[1]>0 else -1)
    else:
        u,v=U[1]//c,V[1]//c
        k=pow(u,-1,abs(v)) if abs(v)>1 else 0
        b=U[0]*k+V[0]*((1-k*u)//v)
    return a,b%a,c

def short_vectors(U,V,T):
    det=determinant(U,V)
    length=U[0]**2+U[1]**2
    dp=U[0]*V[0]+U[1]*V[1]
    qmax=isqrt(2*T*T*length)//det
    for q in range(-qmax,qmax+1):
        if not q:
            for sgn in (-1,1): yield sgn*U[0],sgn*U[1]
            continue
        span=isqrt(2*T*T*length-q*q*det*det)
        for r in range(-((q*dp+span)//length),(-q*dp+span)//length+1):
            yield r*U[0]+q*V[0],r*U[1]+q*V[1]

def convergents(a,b,limit):
    h0,h1,k0,k1=0,1,1,0
    while b:
        z,r=divmod(a,b);h,k=z*h1+h0,z*k1+k0
        if k>limit:break
        yield h,k
        h0,h1,k0,k1=h1,h,k1,k;a,b=b,r

def run(forms,opt,target,B,cap):
    f=forms[3]
    scale=1<<((8*B*B).bit_length()+2)
    CC=[chart_constants(ff,scale) for ff in [f,f[::-1]]]
    Kall=1;branches=[]
    for pp,rows in opt.items():
        p=int(pp);E=max(row[0] for row in rows);Kall*=p**E
        if E:
            uniq={(e,c,h,r) for e,c,h,r,_ in rows if e}
            assert any(not row[0] for row in rows)
            gain=min([E/3]+[(E-e)/3+h for e,_,h,_ in uniq])*math.log10(p)
            branches.append((gain,p,E,sorted(uniq)))
    branches.sort(reverse=True)
    stats=[0,0,0];answers=set();parameters=set()
    def check(x,y):
        if gcd(x,y)!=1 or max(abs(x),abs(y))>B:return
        F=ev(f,x,y)
        if not F:return
        pos=[ev(poly,x,y) for poly in forms[:3]]
        if all(v%F==0 for v in pos):
            xyz=tuple(v//F for v in pos)
            assert sum(w**3 for w in xyz)==target
            answers.add(xyz)
            parameters.add((x,y) if y>0 or (y==0 and x>0) else (-x,-y))
    def descend(U,V,K,j):
        M=determinant(U,V);bounds=[]
        for fl,roots in CC:
            # Above the first bound the off-root cells contribute no solutions.
            outside=nthroot(K*fl.denominator//fl.numerator,6) if fl else 0
            rt={a:nthroot(4*K*s.denominator//(M*s.numerator),4) for a,s in roots.items()}
            bounds.append((min(B,max(outside,max(rt.values(),default=0))),rt))
        T=max(a for a,_ in bounds)
        if j<len(branches) and T*T>cap*M:
            _,p,E,rows=branches[j]
            rem=K//p**E
            descend(U,V,rem,j+1)
            for e,chart,h,r in rows:
                u,v=insert(U,V,chart,r,p,h)
                descend(u,v,rem*p**e,j+1)
            return
        stats[0]+=1
        if T*T>cap*100*M:
            raise RuntimeError(f'Terminal lattice has area estimate {T*T//M}')
        for x,y in short_vectors(U,V,T):
            if max(abs(x),abs(y))<=T and y>=0:
                stats[1]+=1
                if gcd(x,y)==1 and abs(ev(f,x,y))<=K:check(x,y)
        for swap,(lim,rr) in enumerate(bounds):
            uu=U[::-1] if swap else U;vv=V[::-1] if swap else V
            a,b,c=hnf(uu,vv)
            for root in rr:
                for k,l in convergents(c*root-b*scale,a*scale,B//c):
                    x,y=a*k+b*l,c*l
                    if y<=T or abs(x)>y:continue
                    stats[2]+=1
                    if abs(ev(f if not swap else f[::-1],x,y))<=K:
                        check(y,x) if swap else check(x,y)
    descend((1,0),(0,1),Kall,0)
    return parameters, answers, stats
