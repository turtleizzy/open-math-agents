# A local restriction on the pure cubic norm plane

Let \(u\in\mathbf Z,\ 3\nmid u\), \(\theta^3=3u\),
\(F=\mathbf Q(\theta)\), \(K=\mathbf Q(\omega)\) with
\(\omega^2+\omega+1=0\), \(L=F K\).
Write \(N\) for \(N_{L/K}\) and also its restriction \(N_{F/\mathbf Q}\).
These norms are
\[
   N(a+b\theta+c\theta^2)=a^3+3u b^3+9u^2 c^3-9uabc.
\]

**Theorem.** Suppose \(P,Q\in F\) and
\(N(P+\omega Q)=x+\omega y\) with \(x,y\in\mathbf Z\) and
\(3\nmid y(x+y)\). Then
\[
               x+y\ne N(\mu P+\lambda Q)
             \qquad(\mu,\lambda\in\mathbf Q).
\]
Thus a norm construction with this condition cannot return an integral
triple at any level \(3\parallel n\), since the three cubes then have the
same nonzero residue modulo 9. The restriction is specific to the
indicated choice of norm and linear span.

The [Lean file](Dec29AGINormPlane.lean) checks the norm expansions
and all the integer divisibility arguments.

## Proof

The case \(P+Q=0\) gives \(x+\omega y=3(1+2\omega)NQ\) and
\(x+y=3x\), impossible. Put \(R=P+Q\), \(t=Q/R\). Write
\(t=(a+b\theta+c\theta^2)/d\) with primitive integral coefficients,
\(d\ne0\). Put \(D=N(a+b\theta+c\theta^2)\). The lemmas **expand**
and **eisenstein** give
\[
 d^3N(1+(\omega-1)t)=X+\omega Y,\quad
 X=d^3-3ad^2+3D,\qquad
 Y=3ad^2-9(a^2-3ubc)d+6D.
\]
In particular \(yX=xY\). Reducing modulo 3 gives \(3\mid d\).
Then \(3(y-2x)D\equiv0\bmod27\), so \(9\mid D\) since
\(3\nmid y-2x\). This implies first \(3\mid a\), then \(3\mid b\).

Replace \(a,b,d\) by \(3a,3b,3d\), respectively, keeping \(c\)
unchanged. Put
\[
              B=a^2-ubc,\qquad C=3a^3+9ub^3+u^2c^3-9uabc.
\]
Now \(3\nmid cC\) by primitivity, \(D=9C\), and
\[
           X/27=d^3-3ad^2+C,\qquad
           Y/27=3ad^2-9Bd+2C.
\]
Reducing the relation after division by 27 gives \(3\nmid d\), for
otherwise \((y-2x)C\equiv0\bmod3\). This is the lemma **slope**.
The sum divided by 27 is \(d^3-9d B+3C\), as in **scaled**.

Write \(\mu=m/r,\ \lambda-\mu=h/r\) with primitive integers \(m,h,r\).
Assuming the equality in the theorem, divide by \(NR\) and clear
denominators. The identity **scalar** yields
\[
 3r^3(d^3-9d B+3C)=3m^3d^3+9m^2hd^2a+9mh^2d B+h^3 C.
\]
Reducing modulo 3 gives \(h=3k\). After division by 3 we get
\(r^3\equiv m^3\bmod3\), so \(r\equiv m\bmod3\) and \(3\nmid r\).
Consequently \(r^3\equiv m^3\bmod9\), and reducing the divided
equation modulo 9 gives \(3r^3 C\equiv0\bmod9\), impossible.
This is the lemma **impossible**.

## A related Kummer family

Here is a direct family of rational triples on a two-variable surface
with a separate, integral version of the obstruction. Take any
\(n\in\mathbf Z\setminus\{0\}\). For \(T,x,m\in\mathbf Q\) put
\[
 A=T^3+4n,\quad B=T^3+n,\qquad
 m^2(1+4x^3)=TA,\qquad mB\ne0 .
\]
For \(T\ne0\), writing \(t=1/T,\ h=T^2/m\) gives
\(1+4x^3=h^2(1+4n t^3)\), the usual Kummer equation for the
two elliptic curves with right sides \(1+4x^3,\ 1+4nt^3\).
Put
\[
 S=\frac{3(m^2-T^4)}{4B},\quad
 R=\frac{9T^2m^2-A^2}{12mB},\quad
 X=(S+R)/2,\quad Z=(S-R)/2,\qquad
 Y=x(S+T).
\]
Then \(X^3+Y^3+Z^3=n\). Indeed \(S+T=(3m^2+TA)/(4B)\) and
\(S^3+3SR^2+4Y^3=4n\) after multiplying by \(64m^2B^3\).
This is **family** in the [second Lean file](Dec29AGIKummer.lean).

**Integral restriction.** If \(X,Y,Z\) are integers then \(T,m\)
are integers, \(m\mid A^2\), \(A x\) is an integer, and \(3\parallel n\)
is impossible.

To prove this, eliminate \(m\) between
\[
 3mR=2T^3+3ST^2-4n,\qquad 3m^2=3T^4+4SB.
\]
The first formula follows from **difference**. Substitution yields
the monic equation
\[
 T^6+3S T^5+9XZ T^4-(4n+3SR^2)T^3-6SnT^2+n(S^3+4Y^3)=0
\]
as checked in **eliminate**. Thus \(T\) is an integer. So is \(m\)
since \(3m^2\) is integral. The expression for \(R\) now gives
\(m\mid A^2\), and
\[
                 A^3+4(Ax)^3=T(A^2/m)^2
\]
forces \(Ax\) integral as well, by clearing the denominator of its cube.
If \(3\parallel n\), then \(3\mid R\) by the residues of the three
cubes. Reducing \(3mR=2T^3+3ST^2-4n\) modulo 3 gives \(3\mid T\);
reducing again modulo 9 now gives \(9\mid n\). The last contradiction
is **obstruction**.

For example \(T=1,\ m=-25,\ x=-2/5\) gives the integral triple
\((5,-2,-1)\) at \(n=116\). The monic parameter constraint and the
local obstruction apply to this particular map. They impose no
condition on arbitrary triples at a fixed level.
