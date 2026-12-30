# A rank-preserving Pell orbit with one integral coordinate

Let \(n\ne0\) be an integer with \(n\not\equiv4,5\bmod9\).
We may assume \(n>0\) by negating all coordinates, and use
the following models with their smooth projective completions.
\[
 D_m:\ U^3+mV^3=n,\qquad E_m:\ x^3+y^3=m,\qquad
 W_j:\ Y(Y+j)=X^3.
\]
Rank means rational rank of the Jacobian.

**Theorem on paper.** There is a single real quadratic Pell
orbit giving infinitely many negative integers \(u\) with
\(m=n-u^3>0\) having all of the following properties.

* The equation \(E_m\) has integral points over every
  \(\mathbf Z_p\), and has positive odd rational rank.
* The point \((u,1)\) of \(D_m\) is integral. There is a second
  point \((v/y,1/y)\), with \(v<0\) integral, \(y>1\) integral,
  \((v,y)=1\), and
  \[
                    m=n-u^3=ny^3-v^3.                           \tag{1}
  \]
  The integral points \((nu,nu^3),(nvy,nv^3)\) on \(W_{nm}\)
  are independent. In particular \(D_m\) has rank at least two.
* For a fixed positive integer \(m_*\) the number \(m=m_* L\)
  satisfies \((L,3nm_*)=1\) and every prime of \(L\) splits
  completely in \(\mathbf Q(\omega,\sqrt[3]n)\), with \(\omega\)
  a primitive cube root of unity.
* Among the resulting \(m\le H\), at least \(\gg_n\log H\)
  **distinct rational cube classes** occur for large \(H\).

We can insist on **any fixed progression** for \(u\), subject
to compatibility with the necessary local tests
\[
        n-u^3\in\{0,\pm1,\pm2\}\qquad\text{modulo nine and seven}.
                                                                    \tag{2}
\]
Here compatibility means simultaneous solvability in the
progression. In this version the constants can also depend on
the progression. In particular any fixed cube divisor, coprime
to 21 and admitting the required cube root of \(n\), can be
imposed on \(m\). The parities of the ranks of \(E_m\) and
\(D_m\) are constant along the orbit. We can choose the parity
of \(E_m\) either way if the assertion of positive rank is
omitted in the even case.

**Simultaneous higher rank.** Without the prescribed progression,
we can have \(D_m\) of odd rank at least three along with
\(E_m\) of positive odd rank, except in exactly this situation:
\[
 \begin{gathered}
 \text{every prime }p\equiv2\bmod3\text{ has }v_p(n)\equiv0\bmod3,\\
                   v_3(n)=1\quad\text{or}\quad v_3(n)\equiv2\bmod3 .
 \end{gathered}                                                     \tag{3}
\]
In (3) opposite parities are forced on **every** integral
coordinate slice \(m=n-u^3\ne0\) satisfying (2), even outside
our construction.

For example when \(n=d^3>0\), the construction gives two
independent integral representations of \(m\) as a sum of
positive cubes, with one summand \(d^3\) fixed:
\[
                         m=d^3+(-u)^3=(dy)^3+(-v)^3 .
\]
The rank of \(E_m\) is then odd and at least three.

The local and rational pair conditions alone hold for much
larger families by the [prime-coordinate method](Dec26IntegerCoordinateBSD.md).
The new feature here is an integral first mark and a second
independent integral image at a fixed level, with all new prime
support split along an explicit recurrence. Compare
[the binary sextic](Dec29ICNSextic.md), where the coefficients
are squarefree but the two marks on \(D_m\) have large
denominators, and [the other Pell action](Dec26RSIntegralPell.md),
which moves integral points on a different elliptic curve.

For the three-cube problem an integral pair on even one \(E_m\)
here would suffice. In terms of the positive cube-free
representative \(m_0\) with \(m=m_0 r^3\), we have an integral
point \((u,r)\) on \(D_{m_0}\). It remains to obtain a rational
point on \(E_{m_0}\) with denominator dividing \(r\).
The two integral points on \(W_{nm}\) do not supply that pair.

## A recurrence through the chosen coordinate

Take a negative integer \(c\) with \(|c|^3>n\). Put
\[
       m_* = n-c^3,\quad K=4c^6-n^2,\quad \Delta=3K,\quad
       w=n/c^2 .
\]
We will choose \(c\) so \(\Delta\) is nonsquare.
The line condition \(v-u=w(y-1)\), combined with
\(v^3-u^3=n(y^3-1)\) for \(y\ne1\), gives
\[
                 v^2+vu+u^2=c^2(y^2+y+1).                       \tag{4}
\]
Set \(r=y-1,\ S=c^2(v+u),\ T=Kr+6c^6\).
The resulting conic is
\[
 \begin{aligned}
        3S^2&=Kr^2+12c^6r+12c^6,\\
        T^2-\Delta S^2&=12c^6(n^2-c^6).                         \tag{5}
 \end{aligned}
\]
It has the integral seed \(T=6c^6,\ S=2c^3\),
corresponding to \(y=1,\ u=v=c\).

For any prescribed integer modulus \(M>0\), take a positive unit
\(\lambda>1\) of norm one in \(\mathbf Z[\sqrt\Delta]\)
congruent to one modulo \(2c^2 K M\), by taking a power of a
Pell unit in the finite residue ring. Use
\[
             T_j-S_j\sqrt\Delta=(6c^6-2c^3\sqrt\Delta)\lambda^j .
\]
The conjugate tends to zero, so \(T_j\to+\infty\),
\(S_j\to-\infty\), both of size \(\asymp\lambda^j\) in
absolute value. Recover
\[
 r=(T_j-6c^6)/K,\quad y=r+1,\quad
 u=(S_j-nr)/(2c^2),\quad v=(S_j+nr)/(2c^2).                      \tag{6}
\]
They are integral with \(y\equiv1,\ u\equiv v\equiv c\bmod M\).
For all large \(j\) we have \(y>1\) and \(u,v<0\), since
\[
                S_j/r\longrightarrow -\sqrt{K/3}<-n .
\]
In particular \(y,|u|,|v|\asymp\lambda^j,\ m\asymp\lambda^{3j}\).
The coordinates satisfy (1) and (4), by substitution in (5).
[Lean identities for the Pell action](Dec29ICNPell.lean)

For a direct integer formula, take a norm-one element with
coefficients \(A=1+2c^2KM a,\ B=2c^2KM b\) and multiply
\(6c^6+2c^3\sqrt\Delta\) by \(A+B\sqrt\Delta\).
The preceding sequence uses \(\lambda^{-j}\) for this element.
Put
\[
   e=6c^6a+6c^3Kb,\qquad f=2c^3Ka+6c^6Kb .
\]
Then \(y=1+2c^2M e,\ u=c+M(f-ne),\ v=c+M(f+ne)\).
The [integer output theorem](Dec29ICNPellInteger.lean)
takes just \(cK\ne0\) and the norm-one equation as hypotheses
and proves (1), the congruences, divisibility of \(m\)
by \(m_*\) if \(m_*\mid M\), and the two integral Weierstrass
equations.

## Why all new primes split

Take \(\mathcal B\) to be the primes of
\(42nc(n^2-c^6)m_*\), together with all primes in the prescribed
modulus. Choose \(M\) divisible by that modulus and by
\(p^{2+v_p(m_*)}\) at every \(p\in\mathcal B\).
At these primes \(m\) has exactly the valuation of \(m_*\)
and \(y\) is a unit. In particular \(m/m_*\) is an integer
prime to all of \(\mathcal B\).

Let \(p\mid m\) outside \(\mathcal B\). In the residue field
we have \(u^3=n,\ v^3=ny^3\). If \(v=uy\) and \(y\ne1\),
then \(c^2u=n\) by the line condition, forcing \(n^2=c^6\).
If \(v=uy\) and \(y=1\), equation (4) instead gives \(u^2=c^2\),
again impossible. Thus \(v\ne uy\), which also shows \(y\ne0\)
since \(y=0\) would give \(v=0\). This proves \((y,v)=1\):
any common prime must divide \(m\) by (1).
We have distinct cube roots \(u,v/y\) of \(n\bmod p\).
Hence \(p\equiv1\bmod3\) and \(p\) splits as claimed.
[Lean field argument](Dec29ICNPellLabels.lean)

## Heights and the gap in a cube class

As in the [sextic height proof](Dec29ICNSextic.md#three-collinear-points-of-equal-leading-height),
the two points \([u:1:1],[v:1:y]\) on
\(U^3+mV^3=nD^3\) lie on the line
\[
             U=wD+IV,\qquad I=u-w .
\]
The third point has \(V=1\) with
\[
      D=-3w^2I/(w^3-n)-1-y,\qquad U=wD+I ,
\]
since \(w^3\ne n\). The three points all have \(U,D\) of
absolute values \(O(\lambda^j)\), with a common fixed positive
integer \(C\) clearing all denominators. They satisfy
\(n(CD)^3-(CU)^3=C^3m\), so the maximum of \(|CU|,|CD|\)
is \(\gg\lambda^j\).

The gcd of \(CU,CD\) is bounded even without squarefreeness.
It divides \(C(c^2u-n)=c^2 CU-n CD\) and \(C^3 m\), hence
also the nonzero constant \(C^3n(n^2-c^6)\) by
\[
      n(n^2-c^6)=c^6(u^3-n)
                 -(c^2u-n)((c^2u)^2+c^2u n+n^2).
\]
In particular \(D\ne0\) for all large \(j\).
Thus the three projective ratios \([U:D]\) have logarithmic
height \(\log(\lambda^j)+O(1)\).
Over the algebraic closure identify this cubic with
\(x^3+y^3=z^3\) by
\([U:V:D]\mapsto[U:\sqrt[3]m V:\sqrt[3]n D]\), using the
flex \([1:-1:0]\) as origin. Since \(x/z\) has pole divisor
linearly equivalent to three times the origin, the three images
have canonical heights \(\frac13\log(\lambda^j)+O(1)\).
Their sum is zero by collinearity. The off-diagonal pairing of
the first two is therefore
\(-\frac16\log(\lambda^j)+O(1)\), giving positive determinant
of the height matrix and independence for all large \(j\).

The nonconstant map to \(W_{nm}\) with formula
\((nUD/V^2,nU^3/V^3)\) sends that geometric origin to a flex.
It is an isogeny followed by a torsion translation over the
algebraic closure, giving the claimed independent integral
images and an isogeny of Jacobians over the rationals. When
\(n=d^3\), the map \((dD/V,-U/V)\) to \(E_m\) is an isomorphism
preserving flexes and gives the asserted independent pairs.

For the count, take two values in the same cube class, written
\[
      m_1=n+a^3=d r^3,\qquad m_2=n+b^3=d s^3,
      \qquad a,b,d>0,\quad 0<r<s,
\]
with integers throughout. Then
\[
           (br)^3-(as)^3=n(s^3-r^3)>0 .
\]
The left side is at least \((as)^2\) by the integer gap.
Thus \(a^2<ns\), and \(m_2\gg_n m_1^2\) as \(m_1\to\infty\).
[Lean gap inequality](Dec29ICNPellGap.lean)
The Pell sequence is eventually strictly increasing in \(m\),
since \(m/\lambda^{3j}\) tends to a positive constant.
There are \(\gg\log H\) terms with \(H^{2/3}\le m\le H\),
which are consequently in distinct cube classes.

## Choosing the seed and preserving parity

For the parity assertions we use the external
[rank theorem over the rationals](https://math.mit.edu/~drew/openai-bsd/)
and the functional equation as in
[the coordinate rank calculation](Dec26IntegerCoordinateBSD.md).
For a positive integer \(d\), set
\[
\begin{aligned}
 \rho(d)&=\#\{p\equiv2\bmod3:\ 3\nmid v_p(d)\},\\
 \delta(d)&=
 \begin{cases}
 1 & v_3(d)\equiv1\bmod3,\\
 1 & v_3(d)\equiv0\bmod3,\quad d/3^{v_3(d)}\equiv\pm1\bmod9,\\
 0 & \text{otherwise}.
 \end{cases}
\end{aligned}
\]
The [root number formula](Dec26IntegerCoordinateBSD.md#prescribing-the-signs)
for \(E_d\) is \((-1)^{\rho(d)-\delta(d)-1}\), by passing to
the positive cube-free representative. Removal of cubes of
units at three changes a residue only by a sign. We have
\(\rho(m)=\rho(m_*)\), \(\delta(m)=\delta(m_*)\), and likewise
after multiplying each argument by \(n\). Indeed the unit
part modulo nine is fixed by our choice of \(M\) and all
new prime factors are split. The rank of \(D_m\) equals that
of \(E_{nm}\) by the map to \(W_{nm}\) and the standard
three-isogeny. Thus both rank parities are preserved.

Here is an elementary reduction of the seed choice to the
squarefree sieve for one cubic. Start with the fixed progression
and choose classes at three and seven satisfying (2). With no
progression required, these exist for every admissible \(n\)
by the [finite checks](Dec29ICNPellResidue.lean).
At an additional prime \(p_0>7\) congruent to two modulo
three outside \(n\) and the modulus, take \(c\equiv0\bmod p_0\).
Then \(\Delta\equiv-3n^2\bmod p_0\) is nonsquare since
there is no nontrivial cube root of unity there.
Include all primes of \(6n\), the fixed conditions, and
\(p_0,7\) in a fixed set \(\mathcal A\).
Refine the classes at each of these primes to give a fixed
finite valuation for \(m_*=n-c^3\), and to fix the unit part
modulo nine at three. This is possible by choosing a lift
which is not an exact root and then fixing enough digits.

Take another prime \(p_1>7\), \(p_1\equiv2\bmod3\),
outside \(\mathcal A\). We can require \(p_1\nmid m_*\) or
\(p_1^2\parallel m_*\) by classes modulo \(p_1^3\), since
cubing is bijective modulo \(p_1\) and the root is simple.
In either case there are arbitrarily large negative \(c\)
with \(m_*\) squarefree outside \(\mathcal A\cup\{p_1\}\).
Indeed the finite sieve excludes at most three classes modulo
each remaining prime square, giving a positive product of
local proportions. The large-prime tails tend to zero by
[Hooley's cubic squarefree sieve](https://doi.org/10.1515/crll.1968.229.147)
for \(X^3+n\) when \(n\) is not a cube, as in
[the simultaneous cubic sieve](reciprocal_squarefree_twists.md).
For \(n=d^3\) the polynomial factors as
\((X+d)(X^2-dX+d^2)\); the factors are coprime outside
\(3d\). For \(X\le B\) a prime whose square divides either
factor is \(O_d(B)\), and the tail beyond \(Y\) is bounded
by \(O_d(B/Y+\pi(O_d(B)))\) inputs by summing root counts.
This suffices by taking \(B\) large first.

The remaining positive squarefree part of \(m_*\), after
removal of all these fixed powers and the possible \(p_1^2\),
has the same residue modulo three for the two choices.
Its number of inert primes therefore has the same parity.
The switch at \(p_1\) changes \(\rho(m_*)\) by one modulo
two and keeps \(\delta(m_*)\) fixed. This gives either sign.
Take the negative sign for positive odd rank. The local
pair assertion follows from (2): at three and seven the
residue solutions have a unit coordinate and lift, using
that units congruent to \(\pm1\bmod9\) are local cubes at
three. At other primes dividing \(m\) lift \((1,-1)\);
for a unit at a prime \(2\bmod3\) the unit itself is a cube.
At the remaining primes \(p\ge13\) use the Hasse bound
and lift a smooth point away from infinity.

## The simultaneous sign test

The difference modulo two between the two sign exponents
depends only on the primes dividing \(3n\). All the local
choices below are imposed before the preceding seed sieve,
so we may still give \(E_m\) negative sign afterward.

Suppose first that some \(p\equiv2\bmod3\) has
\(a=v_p(n)\not\equiv0\bmod3\). At this prime we may take
\(c\) a unit, giving \(v_p(m_*)=0\), or sufficiently divisible,
giving \(v_p(m_*)=a\). In the former case this prime contributes
one to \(\rho(nm_*)-\rho(m_*)\). In the latter case it contributes
zero since neither \(a\) nor \(2a\) is divisible by three.
Thus the two signs can be made equal.

Otherwise \(\rho(nm)=\rho(m)\) on all slices. Write \(e=v_3(n)\).

* If \(e\equiv0\bmod3\), take \(c\) sufficiently divisible by
  three that \(m_*\) has the same valuation and unit part modulo
  nine as \(n\). This satisfies (2) at three by admissibility.
  The unit part of \(nm_*\) is the square of that of \(n\)
  modulo nine. A unit has square congruent to \(\pm1\bmod9\)
  exactly when it is itself congruent to \(\pm1\bmod9\).
  Thus the two indicators \(\delta\) agree.
* If \(e\equiv1\bmod3\) and \(e\ge4\), take \(c\) a unit at
  three. Then \(m_*\equiv\pm1\bmod9\), so both indicators
  equal one.
* If \(e=1\), any slice satisfying (2) has \(m\equiv\pm2\bmod9\).
  Hence \(\delta(m)=0\), \(\delta(nm)=1\).
* If \(e\equiv2\bmod3\), either \(3v_3(u)>e\), including \(u=0\),
  or \(3v_3(u)<e\). In the first case \(v_3(m)=e\), yielding
  indicators zero and one respectively. In the second case
  \(v_3(m)=3v_3(u)\), with unit part congruent to \(\pm1\bmod9\)
  since \(e-3v_3(u)\ge2\). The indicators are then one and zero.

This proves the claimed boundary (3).

## Verification scope

Five Lean files check the Pell norm action and the two marks,
the field argument forcing splitting, the gcd identity,
the gap inequality and small congruences. The unit construction,
squarefree sieve, heights, isogenies, rank and parity,
asymptotic count and local lifting remain on paper.
