"""Regenerate and compare the four integer polynomial charts using PARI/GP.

Run python3 verify_bounded_three_return.py [path-to-gp].
The Lean polynomial identity checks are independent of PARI.
"""
from pathlib import Path
import json
import re
import subprocess
import sys


GP_PROGRAM = r"""
del=Mod(x,x^2+6);
coeffs(f)=vector(poldegree(f,'t)+1,i,polcoef(f,i-1,'t));
chart(res,step,j)={
 my(k=res+step*t,d=k-1,S=k+2,K=(S^3-3*k)/3,g=2+d*del/6,h=2-d*del/6,
    Q=[S-g^2/h,S-h^2/g,S-K/(g*h)],P=ellmul(ellinit([0,2]),[-1,1],j),
    m=-1/P[1],c=P[1]/P[2],u0=subst(polcoef(lift(Q[1]),1,x),t,0),
    x0=subst(polcoef(lift(Q[1]),0,x),t,0));
 if(valuation(u0+x0*c/2,3)==valuation(res-1,3),c=-c);
 my(V=[1+del*m*c,-del*c,-1+del*m*c],H=sum(i=1,3,Q[i]*V[i]^2),
    J=sum(i=1,3,Q[i]^2*V[i]),R=Q-J/H*V,
    r=vector(3,i,polcoef(lift(R[i]),0,x)),W=vector(3,i,polcoef(lift(R[i]),1,x)),
    Z=r-3*sum(i=1,3,r[i]*W[i]^2)/sum(i=1,3,W[i]^3)*W,
    L=lcm(vector(3,i,denominator(Z[i]))),A=concat([L],vector(3,i,L*Z[i])));
 A=A/content(vector(4,i,content(A[i])));
 if(sum(i=2,4,A[i]^3)!=3*k*A[1]^3,error("level"));
 print([res,step,j,vector(4,i,coeffs(A[i]))]);
}
chart(4,9,3);chart(7,9,3);chart(10,27,9);chart(19,27,9);
"""


def main():
    gp = sys.argv[1] if len(sys.argv) > 1 else "gp"
    lean = Path(__file__).with_name("BoundedThreeReturnCharts.lean").read_text()
    process = subprocess.run(
        [gp, "-fq"], input=GP_PROGRAM, text=True, capture_output=True, check=True
    )
    if process.stderr.strip():
        raise RuntimeError(process.stderr)
    rows = [json.loads(line) for line in process.stdout.splitlines() if line.strip()]
    expected = [(4, 9, 3), (7, 9, 3), (10, 27, 9), (19, 27, 9)]
    if [tuple(row[:3]) for row in rows] != expected:
        raise ValueError("PARI did not return all four prescribed charts")
    for residue, step, index, coefficients in rows:
        for name, generated in zip("dabc", coefficients, strict=True):
            pattern = rf"private def {name}{residue} : List ℤ := (\[[^\]]*\])"
            match = re.search(pattern, lean)
            if not match or json.loads(match.group(1)) != generated:
                raise ValueError(f"Coefficient table {name}{residue} differs")
        degrees = [len(column) - 1 for column in coefficients]
        print(f"k = {residue} + {step}t, index {index}, degrees {degrees} verified")


if __name__ == "__main__":
    main()
