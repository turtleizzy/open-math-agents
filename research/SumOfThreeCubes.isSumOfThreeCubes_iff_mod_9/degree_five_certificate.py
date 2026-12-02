"""Check the obstruction to degree-five polynomial representations over Q.

Suppose A^3+B^3+C^3 is nonconstant linear, and the largest degree is five.
FLT for cubes applied to the coefficients of t^5 lets us permute A,B,C so
that A and B have opposite leading terms and C has degree at most four.
Set S=3(A+B), Q=(A-B)/2 and P=-C. Their cube sum is
S*Q^2-P^3+S^3/108. S cannot vanish since a polynomial cube is never
linear. If deg S=d, the first term has degree d+10 greater than 3d, so
3 deg P=d+10. This forces d=2 and deg P=4. Write s,p,q for the leading
coefficients of S,P,Q. Then p^3=s*q^2. In each polynomial substitute
t=(p/q)*u-S[1]/(2*s) and multiply by 1/(s*(p/q)^2). Now all three are
monic, S has zero linear coefficient, and the residual still has degree one.

After division by the monic quadratic S, the residual has degree at most
one precisely when Q squared equals the quotient of (P^3-S^3/108) by S.
The quotient is monic of degree ten. Comparing degrees nine down to five
fixes each remaining coefficient of Q. The bottom five coefficient
identities are the input equations below.

The generator matrix and each Horner quotient come from Singular.
Their exact identities are checked by polynomial arithmetic over Q before
they are used. No claim about completeness of a Groebner basis is required.
The final homogeneous rational-root test uses the numerator and denominator
modulo 17. No previously saved computation is needed.

Run with Python 3, SymPy, and Singular 4 on PATH, or pass --singular PATH.
The companion QuinticEliminant.lean checks the final rational-root argument.
Ideal membership is checked by exact computer algebra external to Lean.
"""

import argparse
import ast
import re
from pathlib import Path
import subprocess
import tempfile

from sympy import Poly, QQ, symbols


# Descending coefficients in powers of h^3, from degree 66 to zero.
ELIMINANT = (
    31490253410802958862365261990336102528198486094770847971540992,
    -5659233251857265755147292453650469604183818839422202055491584,
    493912641169250502885842567746965607192188538945133497810944,
    -29556815740445071218337802364588584956220945788072271806464,
    1313306421400816081412877573700860710798891696844680724480,
    -51533345983315779619648152644152278758562837018936606720,
    2237532397969749621500411630326547978001779512829804544,
    -97300317824071340699296165238173279733626490195017728,
    3517726456272965345711748031781868301752265240215552,
    -82919747111829882385531230087372901738966532751360,
    603590846348868210388116568475419350253267058688,
    30567593276159714603008626401025519168427917312,
    -1361928733060071025449414364138629961560883200,
    26102735504981239582551556319626659738157056,
    -215311440654737359584410096366729406971904,
    724087408357427576349216893292016828416,
    -293088623327901620721250394764048128,
    101851834097030019709716867820032,
    210406783068130832318345472,
    -13776119035120152180576,
    -45596167046395344,
    -5831793440,
    25,
)
MODULUS = 17


def input_equations():
    t, a, b, c, d, h = symbols("t a b c d h")
    domain = QQ.poly_ring(a, b, c, d, h)

    def poly(expr):
        return Poly(expr, t, domain=domain)

    s = poly(t**2+h)
    p = poly(t**4+a*t**3+b*t**2+c*t+d)
    quotient, _ = divmod(p**3 - (s**3).mul_ground(QQ(1,108)), s)
    q = poly(t**5)
    for exponent in reversed(range(5)):
        delta = (quotient-q**2).nth(5+exponent)
        q += poly(delta*t**exponent/2)
    difference = q**2-quotient
    if difference.degree() > 4:
        raise ValueError("Square-root coefficient recursion failed")
    for exponent in range(5):
        coefficient = Poly(difference.nth(exponent), a,b,c,d,h,domain=QQ)
        integral = coefficient.clear_denoms(convert=True)[1].primitive()[1]
        yield str(integral.as_expr()).replace("**","^").replace(" ","")


def verify_projective_residues():
    # If a reduced denominator vanishes modulo 17, the homogeneous
    # evaluation is the leading coefficient times the numerator to power 66.
    if ELIMINANT[0] % MODULUS == 0:
        raise ValueError("Eliminant vanishes at infinity")
    residues = []
    for h in range(MODULUS):
        value = 0
        for coefficient in ELIMINANT:
            value = (h**3*value + coefficient) % MODULUS
        if value == 0:
            raise ValueError(f"Eliminant vanishes at {h}")
        residues.append(value)
    return residues


def verify_lean_coefficients():
    path = Path(__file__).with_name("QuinticEliminant.lean")
    declaration = re.search(
        r"def coefficients : List ℤ := (\[[^\]]+\])", path.read_text()
    )
    if declaration is None or tuple(ast.literal_eval(declaration.group(1))) != ELIMINANT:
        raise ValueError("Lean and Singular eliminants differ")


def verify_membership(singular):
    program = """ring RR=0,(a,b,c,d,h),dp;
option(redSB);
ideal I=__INPUT__;
matrix M; ideal G=liftstd(I,M);
matrix Z=matrix(I)*M-matrix(G);
if(size(ideal(Z))){print("FAIL generator certificate");quit;}
kill M,Z;
int i;
for(i=1;i<=size(G);i++){G[i]=G[i]/leadcoef(G[i]);}
attrib(G,"isSB",1);
list certCoeff=__COEFFICIENTS__;
poly certRem=certCoeff[1];
poly certNext;
list D;
matrix certDiff;
for(i=2;i<=size(certCoeff);i++)
{
  certNext = h^3*certRem + certCoeff[i];
  D=division(ideal(certNext), G);
  certRem=D[2][1];
  certDiff=matrix(ideal(certNext-certRem))-matrix(G)*D[1];
  if(size(ideal(certDiff))){print("FAIL Horner identity");quit;}
}
if(certRem!=0){print("FAIL final remainder");quit;}
print("CERTIFIED exact membership");
quit;
"""
    program = program.replace("__INPUT__", ",".join(input_equations()))
    program = program.replace("__COEFFICIENTS__", ",".join(map(str, ELIMINANT)))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "verify.sing"
        path.write_text(program)
        checked = subprocess.run([singular,"-q",str(path)], capture_output=True, text=True, check=True)
    # Some versions of Singular continue parsing after errors. Inspect
    # both the explicit successful conclusion and the diagnostic output.
    output = checked.stdout + checked.stderr
    if "CERTIFIED exact membership" not in output.splitlines() or any(
        line.lstrip().startswith("?") for line in output.splitlines()
    ):
        raise RuntimeError(output)


if __name__ == "__main__":
    options = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    options.add_argument("--singular", default="Singular")
    arguments = options.parse_args()
    residues = verify_projective_residues()
    verify_lean_coefficients()
    verify_membership(arguments.singular)
    print("All generator and Horner identities verified over Q.")
    print("Eliminant modulo 17 at 0 through 16:", *residues)
    print("Value at infinity modulo 17:", ELIMINANT[0] % MODULUS)
