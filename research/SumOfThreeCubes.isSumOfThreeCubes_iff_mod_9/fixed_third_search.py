"""Search cancellation families for actual integral triples at target 114."""
import argparse
import json
from math import gcd, prod
from pathlib import Path
from sys import path

from sympy import divisors, integer_nthroot, primerange

path.insert(0, str(Path(__file__).resolve().parent / "residual_cofactors_114"))
from verify import TARGET, local_coefficients


def cubic_residuals(coefficient, limit):
    """Return every positive (x,y) with |x³-F y³|=114 and y<=limit."""
    if coefficient <= 0 or limit <= 0:
        raise ValueError("The coefficient and scale limit must be positive.")
    answers = set()
    if coefficient < 10000:
        for y in range(1, min(500, limit) + 1):
            for value in (coefficient*y**3-TARGET, coefficient*y**3+TARGET):
                if value > 0:
                    x, exact = integer_nthroot(value, 3)
                    if exact:
                        answers.add((int(x), y))
    # If F>=10000, 114/F^(2/3)<1/4. If y>500, 114/y<1/4.
    # Thus |x/y-cuberoot(F)|<1/(4y²) on the remaining range.
    # Use an exact rational within 1/(4 limit²) of the cuberoot.
    bits = (4*limit**2).bit_length()
    denom = 1 << bits
    numer = int(integer_nthroot(coefficient << (3*bits), 3)[0])
    assert numer**3 <= coefficient*denom**3 < (numer+1)**3
    # Any solution is already reduced, since 114 is cube-free. Legendre's
    # continued-fraction criterion now applies to the rational numer/denom.
    h0,h1,k0,k1 = 0,1,1,0
    while denom:
        part, rem = divmod(numer, denom)
        x, y = part*h1+h0, part*k1+k0
        if y > limit:
            break
        if abs(x**3-coefficient*y**3) == TARGET:
            answers.add((x,y))
        h0,h1,k0,k1 = h1,x,k1,y
        numer,denom = denom,rem
    return sorted(answers)


def search(prime_limit, height, digits):
    scale_limit = 10**digits
    forbidden = prod(int(q) for q in primerange(7,4000) if q%3==1 and
                     TARGET%q and pow(TARGET,(q-1)//3,q)!=1)
    local = {q:local_coefficients(q) for q in [7,9,13,19,27,37,73,109,361]}
    counts = {}
    found = []
    coprime_pairs = [(a,b) for a in range(1,height+1) for b in range(1,height+1) if gcd(a,b)==1]
    for p in primerange(5,prime_limit+1):
        if p%9 not in (1,8):
            continue
        h = (p**6-1)//12
        seen = set()
        checked = 0
        for e in divisors(h):
            f = h//e
            if e > f:
                break
            for a,b in coprime_pairs:
                d,r,t = a*b,e*a*a+f*b*b,f*b*b-e*a*a
                A,B,X,Y = d+r,d-r,p**3*d+t,p**3*d-t
                common = gcd(gcd(A,B),gcd(X,Y))
                A,B,X,Y = A//common,B//common,X//common,Y//common
                if X%p==0 or (A,B) in seen:
                    continue
                seen.add((A,B))
                F = A**3+B**3
                assert X**3+Y**3 == p**3*F
                if any(F%q not in allowed for q,allowed in local.items()):
                    continue
                if F%4==0 or F%9==0 or F%361==0 or gcd(F,forbidden)!=1:
                    continue
                # At 19 the chosen scale must be a unit, since 19 divides
                # 114 exactly once. This tests smooth solvability there.
                if F%19:
                    if pow(-F,6,19)!=1:
                        continue
                elif pow(6*pow(F//19,-1,19),6,19)!=1:
                    continue
                checked += 1
                for x,y in cubic_residuals(F,scale_limit):
                    w,k = (x,-y) if x**3-F*y**3==TARGET else (-x,y)
                    triple = [k*A,k*B,w]
                    assert sum(n**3 for n in triple)==TARGET
                    found.append(dict(p=p,a=a,b=b,e=e,f=f,g=k,triple=triple))
                    print(json.dumps(found[-1]),flush=True)
        counts[int(p)] = [len(seen),checked]
        print(p,len(seen),checked,flush=True)
    return dict(prime_limit=prime_limit,height=height,scale_limit=str(scale_limit),
                counts=counts,representations=found)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prime-limit",type=int,required=True)
    parser.add_argument("--height",type=int,required=True)
    parser.add_argument("--digits",type=int,default=100)
    parser.add_argument("--output",type=Path,required=True)
    args=parser.parse_args()
    if args.height<1 or args.digits<0:
        parser.error("Height must be positive and digits nonnegative.")
    assert (1302,29) in cubic_residuals(90498,100) and (17,1) in cubic_residuals(17**3+114,10)
    result=search(args.prime_limit,args.height,args.digits)
    args.output.write_text(json.dumps(result,indent=2)+"\n")


if __name__=="__main__":
    main()
