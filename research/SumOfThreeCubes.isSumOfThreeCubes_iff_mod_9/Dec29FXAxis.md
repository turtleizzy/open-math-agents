# The quadratic statistic at a fixed cubic level, all primes

Put \(F(x)=x_1^3+x_2^3+x_3^3\) and
\[
                Q(x)=-x_1(x_2+x_3)-(x_2-x_3)^2 .
\]
Thus \(F+uQ\) is the first coordinate slice of the [determinant](Dec29FXWitt.md).
At every prime \(p\), for \(k\ge d\ge2,\ p\nmid b\), consider the
normalized Fourier coefficient
\[
 A_{p,k,d}(n,b)=p^{-2k}
    \sum_{\substack{x\bmod p^k,\ x\not\equiv0\bmod p\\ F(x)\equiv n\bmod p^k}}
             {\rm e}_{p^d}(bQ(x)),
 \qquad {\rm e}_q(t)=\exp(2\pi i t/q).
\]
This note evaluates these coefficients exactly. At \(p>3,\ p\nmid n\),
all stationary contributions have the same positive multiplier.
It is important here that the determinant of the quadratic part
in four variables is a square at **each** of the relevant points.

For \(p>3\) let \(m_0,m_1,m_2\) be the numbers of roots in
\(\mathbb F_p\) of \(t^2=-2,\ c^3=2,\ t^2=-6\), respectively.
Then for \(p\nmid n\)
\[
 \boxed{\quad
 A_{p,k,d}(n,b)=p^{-d}\!
    \sum_{r^3=n\bmod p^d}
           \left(m_1 {\rm e}_{p^d}(-br^2)+m_2 {\rm e}_{p^d}(2br^2)\right).
 \quad}                                                            \tag{1}
\]
In particular this vanishes exactly when the root set is empty
or \(m_1=m_2=0\). The nonzero terms have mutually distinct exponents
modulo \(p\). Indeed \(r^2\) distinguishes the cube roots, and the
two kinds cannot collide since \((-2)^3\ne1\bmod p\).
A rational linear combination of \(p^d\)-th roots of unity
can vanish only if its coefficients are constant on each residue
class modulo \(p^{d-1}\), by the cyclotomic polynomial.

For \(p>3,\ p\mid n\), the formula is
\[
 A_{p,k,d}(n,b)=m_0 p^{-3d/2} \gamma_{p,d}(b)
       (p^d{\bf1}_{p^d\mid n}-p^{d-1}{\bf1}_{p^{d-1}\mid n}),          \tag{2}
\]
where \(\gamma=1\) for even \(d\) and
\(\gamma=(p^{-1/2}\sum_{t\bmod p}{\rm e}_p(bt^2))^3\) for odd \(d\).
At two the answer is
\[
 A_{2,k,d}(n,b)=\tfrac14
 \begin{cases}
  {\bf1}_{2\mid n},&d=2,\\
  -{\bf1}_{4\mid n},&d=3,\\
  {\rm e}_4(-b){\bf1}_{8\mid n},&d=4,\\
  {\rm e}_8(-b){\bf1}_{n\equiv8\bmod16},&d=5,\\
  0,&d\ge6.
 \end{cases}                                                       \tag{3}
\]
At three divide formula (6) of [Wild](Dec29FXWild.md) by \(3^{2k}\)
for \(k>d\), and use zero for \(k=d\).

These formulas do not depend on \(k\) once \(k>d\).
For \(p>3\) with \(p\nmid n\), they give a simple correction to
the density of the simultaneous conditions \(F=n,\ Q=m\)
at precisely the singular fibers \(m^3=-n^2,8n^2\bmod p\).
The correction and the base counts are below. They give local
information and do not produce a common integral solution.

## The joint phase

For \(p\ne3\), lifting primitive solutions by the nonzero gradient
of \(F\) reduces to \(k=d\), with exactly \(p^2\) lifts per digit.
Put \(q=p^d\). Use additive orthogonality to obtain
\[
        A_{p,k,d}=q^{-3}\sum_{a\bmod q}\sum_{x\bmod q}^{\rm prim}
                {\rm e}_q\big(a(F(x)-n)+bQ(x)\big).                  \tag{4}
\]
For \(d\ge2\), a contributing residue must be stationary modulo
\(p\), by translating an individual coordinate by \(p^{d-1}\).
We recall the calculation on a nonsingular stationary residue
in dimension \(h\) at odd \(p\). After translation to the unique
stationary lift, removing its phase, and substituting \(p y\),
the sum gains a factor \(p^h\) and the exponent drops by two.
The reduced polynomial has the same nondegenerate quadratic part
modulo \(p\) and no other nonconstant terms modulo \(p\).
Iteration leaves either one or the quadratic Gauss sum in dimension
\(h\). In particular at \(h=4\) and square quadratic determinant
one gets \(q^2\), using the fourth power \(p^2\) of the ordinary
Gauss sum.

Assume now \(p>3\). The Hessian \(H\) of \(Q\) has determinant eight,
so \(p\mid a\) gives no primitive contribution. For a unit \(a\)
put \(u=b/a,\ x=u X/3\). Stationarity in \(x\) becomes
\[
 X_1^2=X_2+X_3,\quad X_2^2=X_1+2X_2-2X_3,\quad
 X_3^2=X_1-2X_2+2X_3.
\]
Besides zero the possibilities are exactly the rows below.
Here \(H_X=2\operatorname{diag}(X)+H\).

| \(X\) | condition | \(F(X)\) | \(Q(X)\) | \(\det H_X\) |
|---|---|---:|---:|---:|
| \((c^2,c,c)\) | \(c^3=2\) | \(8\) | \(-4\) | \(-72/(c^2(c+1)^2)\) |
| \((-2,2+t,2-t)\) | \(t^2=-6\) | \(-64\) | \(32\) | \(-96\) |
| \((2,2+t,2-t)\) | \(t^2=-2\) | \(0\) | \(0\) | \(32\) |

Indeed subtraction gives \((X_2-X_3)(X_2+X_3-4)=0\).
The equal case gives \(X_1=X_2^2\) and \(X_2(X_2^3-2)=0\).
In the other case \(X_1=\pm2\), \(X_2=2+t,\ X_3=2-t\),
\(t^2=X_1-4\). The entries in the table follow by substitution
and all the parameters lift uniquely from their residues.

If \(n\) is a unit use the first two rows. Stationarity in \(a\)
requires \(F(x)=n\), giving \(a=2b/(3r),\ -4b/(3r)\), respectively,
for \(r^3=n\). The phases at these critical lifts are \(-br^2,2br^2\).
For increments \(y,w\) in \(x,a\) the joint quadratic part is
\[
 \frac b2 y^{\mathsf t} H_X y+\frac{u^2}3 w X^{[2]}\cdot y
 =\frac b2\left(y+\frac{u^2}{3b} Xw\right)^{\mathsf t}
     H_X\left(y+\frac{u^2}{3b} Xw\right)
       -\frac{u^4F(X)}{18b}w^2 ,
\]
where \(H_XX=X^{[2]}\) is the vector of coordinate squares.
Its determinant is
\[
        \left(\frac{bu^2}{12}\right)^2(-F(X)\det H_X).
\]
The last factor is \((24/(c(c+1)))^2\) or \((32t)^2\),
respectively, a nonzero square. Thus (4) yields (1).

If \(p\mid n\), only the third row contributes, by translation
in \(a\). For each fixed unit \(a\) the lifted \(x\)-phase
\(aF(x)+bQ(x)\) is zero at these points. The determinant of
the quadratic part in \(x\) is \(4b^3\), so the sum on each
stationary residue gives \(q^{3/2}\gamma_{p,d}(b)\).
Summing \({\rm e}_q(-an)\) over units proves (2).

## The calculation at two

In (4), if \(a\) is odd then \(x\) stationarity modulo two
gives \(x_2=x_3=x_1\) and \(x_1=x_2+x_3\), hence zero.
For \(a=2B\) the only primitive stationary residue in \(x\)
is \((0,1,1)\). Write
\[
          x=(2X,s+v,s-v),\qquad s,v\text{ of opposite parity}.
\]
On this residue \(aF(x)+bQ(x)\) equals
\[
            4(4BX^3+Bs^3+3Bsv^2-bXs-bv^2).
\]
The substitution has determinant of absolute value four and
image consisting of the triples with first coordinate even and
the other two of like parity. Thus the residue has total mass
\(1/8\) in the normalized \(x\)-sum. Within it \(X,s,v\) are
uniform subject only to the parity condition.

For \(d=2\) the phase above contributes one. For \(3\le d\le5\)
the \(4BX^3\) term can be replaced by \(4BX\) modulo \(2^{d-2}\).
Summing in \(X\) forces \(s\equiv4B/b\bmod 2^{d-2}\), so \(v\)
is odd. The respective normalized \(x\)-sums, omitting \(-an\),
are
\[
      -1/16,\qquad {\rm e}_4(-b)/32,\qquad
                                (-1)^B{\rm e}_8(-b)/64.
\]
For \(d\ge6\) put \(l=d-2\). Stationarity in \(X\) forces \(s\)
even, hence \(v\) odd. Translating \(v\) by \(2^{l-2}\)
negates the character, because the derivative \(2v(3Bs-b)\)
has valuation one and \(2l-4\ge l\). Finally sum in
\(B\bmod 2^{d-1}\) with phase \(-Bn/2^{d-1}\), giving (3).

## The two singular fibers and their densities

Suppose \(p>3,\ p\nmid n\) and let \(m\) be the target of \(Q\).
Write \(J=m^3+n^2,\ K=m^3-8n^2\). Let \(N_p\) be the number
of solutions modulo \(p\) with the two prescribed values.
Let \(a_p=p+1-\#E(\mathbb F_p)\) for the projective Fermat cubic
\(E:F=0\). The counts are
\[
 \begin{array}{c|c}
    \text{condition}&N_p\\ \hline
    p\mid J &2p-2m_0-m_1\\
    p\mid K &2p-2m_0-m_2-a_p .
 \end{array}                                                       \tag{5}
\]
The conditions are disjoint. In either row, with \(V=J,K\)
respectively and \(i=1,2\) respectively, put
\(L=\min(k,v_p(V))\), allowing infinite valuation at zero.
Then for \(k\ge1\)
\[
 p^{-k}\#\{x\bmod p^k:F=n,\ Q=m\}
  =N_p/p+m_i\big((L-1)(1-1/p)-{\bf1}_{v_p(V)<k}/p\big).              \tag{6}
\]
Off both rows the left side is simply \(N_p/p\).

To prove (6), invert (1) in \(m\) and keep the conductor one
and \(p\) terms together, contributing \(N_p/p\).
In the first row there is a unique root \(r^3=n\bmod p\)
with \(-r^2=m\bmod p\), given by \(r=-n/m\).
In the second the analogous root with \(2r^2=m\) is \(2n/m\).
Along the lifted root, \(m+r^2\) in the first case, \(m-2r^2\)
in the second, has the same valuation as \(V\), by factoring
the difference of cubes. The remaining summands at \(d\ge2\)
are therefore \(m_i\) times a Ramanujan sum divided by \(p^d\).
This gives (6).

For the base counts put \(u=x_2+x_3,\ v=x_2-x_3,\ a=2x_1-u\)
and \(h=a^2-2m\). The two conditions are equivalent to
\[
        h=a^2+au+u^2+2v^2,\qquad 8n=a^3+3uh.
\]
Consequently away from \(h=0\) one can use \(Y=3hv\)
and the sextic
\[
       Y^2=P(a)=(a^3-6ma-2n)^2-36J.
\]
Indeed \(2P=9h^3-9a^2h^2-3a(8n-a^3)h-(8n-a^3)^2\).
If \(p\nmid JK\), the derivative \(6h(a^3-6ma-2n)\) gives
separability, since \(h=0\) and \(8n=a^3\) would imply \(K=0\).
The smooth projective genus-two curve has two points at infinity.
If its trace is \(\alpha=p+1-\#C(\mathbb F_p)\) then
\[
          N_p=p-1-\alpha-m_0\#\{a:a^2=2m\},
\]
as each forbidden \(a\) has \(m_0\) points on the sextic.

In the two rows of (5), scale \(x\) by \(1/r\) to arrange
\(n=1,\ m=-1,2\), respectively.
For \(m=-1\) the sextic is the square of \(a^3+6a-2\).
Its cubic has \(m_1\) roots by \(a=c^2-c\) with inverse
\(c=(a^2-a+4)/3\). The \(m_0\) forbidden \(a\)'s with
\(a^2=-2\) each remove two points. This gives row one.

For \(m=2\) the sextic is \((a-2)^2(a+4)(a^3-12a-20)\).
The normalized quartic \(Z^2=(a+4)(a^3-12a-20)\)
has projective count \(p+1-a_p\). Indeed \(t=1/(a+4)\) gives
\((t^2 Z)^2=1-12t+36t^2-36t^3\), hence
\(Y_1^2=X_1^3-432\) by \(X_1=12-36t,\ Y_1=36t^2 Z\).
The latter elliptic curve is birational to \(j^3+l^3=1\)
via \(X_1=12/(j+l),\ Y_1=36(j-l)/(j+l)\).
These maps identify the smooth projective models.
Remove the two points at infinity of the quartic and the
\(m_0,m_2\) points with \(a=-2,2\), respectively.
At \(a=-2\) the original equations have no solution, and at \(a=2\)
they give \((u+1)^2+2v^2=-3\). The latter has
\(p-\left(\frac{-2}{p}\right)=p+1-m_0\) solutions, by the split
product or nonsplit quadratic norm. This proves the last count.

## Checks

[Dec29FXAxis.lean](Dec29FXAxis.lean) checks the stationary
classification and table, completion of the joint quadratic part,
the two square identities, the binary-prime phase substitution,
the coordinate and sextic identities and the two fiber polynomials.
The character sums, counts and lifts are paper proofs.
Direct enumeration verified (1)–(3) for all \(n\), \(2\le d\le k\),
units \(1\le b\le5\), and
\((p,k)=(2,7),(5,3),(7,2),(11,2),(13,2),(19,2)\).
