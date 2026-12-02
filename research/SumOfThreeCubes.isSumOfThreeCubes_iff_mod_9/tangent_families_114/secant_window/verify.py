"""Check integrality on the nine secant images up to a primitive parameter bound."""

import argparse
import json
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
from warnings import filterwarnings

from sympy import Poly, Symbol, isprime
from sympy.utilities.exceptions import SymPyDeprecationWarning

from coordinates import C, SUR, get, rows
from local import options
from real_search import controls, ev, run


def archimedean_lower_bound(forms):
    lower = None
    for chart in (forms,[form[::-1] for form in forms]):
        pending = [(-1,1),(0,1)]
        while pending:
            n,q = pending.pop()
            floor = max(controls(form,n,q,1) for form in chart)
            if floor>0:
                lower = floor if lower is None else min(lower,floor)
            else:
                assert q<2**80, "unresolved simultaneous real zeros"
                pending.extend([(2*n,2*q),(2*n+1,2*q)])
    return lower


def tests():
    variable = Symbol("t")
    for a,b,c,d in ((1,0,0,1),(89,-55,34,-21)):
        assert a*d-b*c == 1
        u,v = a*variable+b,c*variable+d
        f = u**6-2*v**6
        h = (2*31*601)*v**6
        forms = [[int(Poly(z,variable).nth(i)) for i in range(7)] for z in (h,-h,f,f)]
        local = {p:options(forms,p) for p in (2,31,601)}
        bound = 200
        found,_,_ = run(forms,local,1,bound,1200)
        golden = set()
        for y in range(bound+1):
            for x in range(-bound,bound+1):
                if gcd(x,y)!=1 or y==0 and x<0:
                    continue
                den = ev(forms[3],x,y)
                if den and ev(forms[0],x,y)%den == 0:
                    golden.add((x,y))
        assert found == golden and len(golden)>=3, (found,golden)


def node(P):
    a = sum(e*c*c*p for e,c,p in zip(SUR,C,P))
    b = sum(e*c*p*p for e,c,p in zip(SUR,C,P))
    point = [b*c-a*p for p,c in zip(P,C)]
    assert point[-1] and sum(e*t**3 for e,t in zip(SUR,point)) == 0
    return abs(point[-1])//gcd(*point)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=100)
    parser.add_argument("--row", type=int, choices=range(9))
    args = parser.parse_args()
    if args.digits<1:
        parser.error("the parameter bound must have positive exponent")
    filterwarnings("ignore", category=SymPyDeprecationWarning)
    tests()
    bound = 10**args.digits
    all_primes = json.loads(Path(__file__).with_name("primes.json").read_text())
    rows_to_test = range(9) if args.row is None else [args.row]
    for i in rows_to_test:
        data = get(rows[i]["P"])
        primes = all_primes[i]
        remainder = data["resultant"]
        for p in primes:
            assert 2<=p<2**64 and isprime(p) and remainder%p==0, p
            while remainder%p==0:
                remainder//=p
        assert remainder==1
        local = {p:options(data["forms"],p) for p in primes}
        assert all(local.values())
        parameters,points,stats = run(data["forms"],local,114,bound,160)
        if points:
            print("Integral endpoints",sorted(points),sorted(parameters),flush=True)
            return
        denominator = node(data["P"])
        assert denominator>1
        content_bound = prod(p**max(r[0] for r in rs) for p,rs in local.items())
        lower = archimedean_lower_bound(data["forms"])*bound**6/content_bound
        digits = len(str(lower.numerator//lower.denominator))-1 if lower>=1 else None
        print(f"Center denominator {data['P'][-1]}, node chord denominator {denominator}, "
              f"parameter bound 10^{args.digits}, coordinate bound "
              f"{'10^'+str(digits) if digits is not None else 'below one'}, "
              f"lattices {stats[0]}, direct candidates {stats[1]}, convergents {stats[2]}.",flush=True)


if __name__=="__main__":
    main()
