# An obstruction for all proportional quartic corrections

In the [two-coordinate quartic lift](Dec27IDGridThird.md), the specific parameters giving the coefficient $126$ miss all levels $n$ with $3\mid n$ and $9\nmid n$. The obstruction survives **every rational choice** of the initial pair, its two correction coefficients and the scale. It restricts that family of representations only.

## Contact equations

Take rationals $a,b,c,e,d$ with
$$
  3(a^2 b+c^2 e)=3(ab^2+ce^2)=a^3+c^3\ne0,\qquad
  n(1-d)=a^3+c^3.
$$
The two output coordinates are $x=a+db$ and $z=c+de$. Expanding gives
$$
  n-x^3-z^3=d^3(n-b^3-e^3).
$$
A third cube on the right would complete the representation if the coordinates were integral. Write $\operatorname{Chart}(n,x,z)$ when rational input data as above exist for the integers $n,x,z$.

The first two equations force
$$
   9ac(ae-cb)^2 = 2(a^3+c^3)^2.
$$
With $r=-(a^3+c^3)/(3a(ae-cb))$ this gives
$$
   c=2r^2a,\qquad 3b=(1+4r^3)a,\qquad 3re=(2r^3-1)a.
$$
Thus the rational slope in the previous lift loses no solutions to the two contact equations. [Lean proof](Dec28EBSlope.lean)

## An integral equation in the slope

Write $r=p/q$ with $p,q$ coprime integers. Define
$$
\begin{aligned}
 H &= 8p^6+q^6,\\
 L &= q(2p^3-q^3)x-p(4p^3+q^3)z,\\
 R &= q(8p^3-q^3)x-4p(p^3+q^3)z.
\end{aligned}
$$
The [coordinate identities](Dec28EBCoordinates.lean) give $q^2L=-aH$, $q^2R=-aH(1-d)$ and $n(1-d)q^6=a^3H$. Eliminating $a,d$ gives the [integer equality](Dec28EBInverse.lean)
$$
                            L^4=-n H^2 R.                       \tag{1}
$$

Suppose $x^3+y^3+z^3=n$ and $3\mid n$, $9\nmid n$. The three cubes are equal nonzero residues modulo nine. In particular $x,z,x+z$ are units modulo three. By (1), $3\mid L$. Reduction modulo three then forces $p+q\equiv0$ and $3\nmid p$. At this slope,
$$
             H\equiv0,\qquad L\equiv-3(x+z)\pmod 9.
$$
These [small residue computations](Dec28EBResidue.lean) make the right hand side of (1) divisible by $3^5$, while $3^2\nmid L$. This contradiction is the Lean theorem [contact_excluded](Dec28EBThree.lean).

## Primes dividing the level

Every prime $\ell>3$ with $\ell\mid n$ and $\ell^4\nmid n$ must divide $xyz$. For $\ell^3\nmid n$ the slope gives the stronger alternatives
$$
 (\ell\mid p,\ \ell\mid x),\qquad
 (\ell\mid q,\ \ell\mid z),\qquad
 (\ell\mid H,\ \ell\mid y).
$$
Indeed $\ell\mid L$. If $\ell\nmid H$ then $\ell\mid R$ by (1) and the [fourth-power test](Dec28EBPrime.lean). The two linear forms $L,R$ have determinant $-3pqH$. Thus if $\ell\nmid pq$ both $x$ and $z$ vanish modulo $\ell$, forcing $\ell^3\mid n$. Otherwise $L$ gives the first or second alternative. If $\ell\mid H$, the coefficient of $x$ in $L$ is a unit and
$$
 \big(q(2p^3-q^3)\big)^3+\big(p(4p^3+q^3)\big)^3
                      =(p^3+q^3)(8p^3-q^3)H .
$$
Consequently $x^3+z^3\equiv0\pmod\ell$, giving the third alternative. [Linear forms](Dec28EBSide.lean) · [Support and labels](Dec28EBSupport.lean)

In the third case $(q^3/(2p^3))^2=-2$ modulo $\ell$. Thus for primes with $-2$ a nonsquare, $\ell\mid xz$ already follows from the chart and $\ell\mid n$, $\ell^4\nmid n$. [Lean proof](Dec28EBSquare.lean)

The Lean namespace is `ThreeCubesResearch.BinaryContact`. The two entry points `Dec28EBThree` and `Dec28EBSquare` together import all nine modules. The displayed axiom lists use subsets of `propext`, `Classical.choice` and `Quot.sound`. The question of representations outside the chart remains open.
