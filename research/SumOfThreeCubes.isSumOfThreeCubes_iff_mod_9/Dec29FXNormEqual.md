# Balanced rows near the equal-coordinate direction

Write \(P(T)=Q(T)F(T)\), \(P(x+\omega y)=x^3+y^3\), and put
\[
                U=(1+\omega)/\sqrt[3]2,\qquad R_m=\operatorname{rad}(m).
\]
Keep the hypotheses and notation for \(n,E,I,L,N\) from
[NormHeight](Dec29FXNormHeight.md). In particular \(n\) is a
signed noncube avoiding \(4,5\bmod9\).

**Theorem.** Fix \(\epsilon>0\). Set
\[
 T_m=\max\{m^{9/20}R_m^{3/20},\
              m^{15/38}R_m^{15/38},\ m^{1/3}R_m^{1/2}\}.
\]
For each positive integer \(m\) and every scale
\(Z_*\ge m^{6+\epsilon}T_m^{72}\) there are integers \(x,y,z,h\),
with \(X=x+\omega y\), satisfying
\[
\begin{gathered}
       n=z^3+hQ(X),\qquad h\equiv F(X)\pmod m,\qquad
                 X/(1-\omega)\in NL^\times,\\
       |x|\asymp |y|\asymp |z|\asymp |h|\asymp Z_*,
       \qquad \gcd(x,y)+\gcd(h,Q(X))\ll1,\\
        -X/z=U+O(T_m^{-2/5}),\qquad
                     |h-F(X)|\ll |z|/m .
\end{gathered}
\]
One may preserve the additional local and prime restrictions and
either common root number in [Switch](Dec29AGISwitch.md).
On a fixed finite set of primes this allows every exponent
\(\gamma>192/5\) for \(Z_*=m^\gamma\). At unrestricted moduli
it allows \(\gamma>66\), with convergence to \(U\).
[NormArc](Dec29FXNormArc.md) gives a better uniform exponent in
an arc without this convergence, and [NormHeight](Dec29FXNormHeight.md)
has faster convergence and arbitrary fixed direction. Here the
defect remains far too large for the congruence to imply zero.

The construction uses only two varying Eisenstein coefficients
in the scaling norm. At the first coefficient we use contact
of order four, together with the Subspace Theorem to obtain
thin lattice boxes for the rotating direction. At the second
we choose a short lattice direction exactly tangent to a cubic
level curve.

## 1. Local preparation

Use the pencil and all the choices of
[NormHeight, Section 1](Dec29FXNormHeight.md#1-input-and-exceptional-places)
through the selection of the local \(Y_p\) at \(p\in S\) with
nonzero derivative in \(l\), postponing the choice of \(p_0\).
We may fix in advance any sufficiently large absolute bound
for the small primes in \(S\). The finite menu of directions
in Section 4 below can be chosen in advance as well.

Clear a fixed positive denominator \(d\) supported on \(S\).
Choose once and for all \(g\in I[\theta]\), close enough to
\(dY_p\) at the primes of \(S\), with multiplication by \(g\)
having nullity at most one modulo every prime outside \(S\).
This follows from the [sieve of Switch](Dec29AGISwitch.md#an-improved-estimate-for-the-sieve)
in a growing box with fixed congruences. In particular every
prime outside \(S\) of the absolute norm of \(g\) splits
completely in \(L\). Call this finite set \(S_g\), and choose
the prime \(p_0\) of NormHeight outside \(S\cup S_g\).
Use the same \(\pi,r_0\) there. We now set
\[
       Y=\frac{g(A+\theta b)}d,\qquad
       \eta=(1-\omega)NY/\pi^k,\qquad A,b\in I ,
       \qquad B=p_0^{k/6}
\]
for \(k\) a large positive multiple of six. Then
\[
        \mathcal T=\Delta\eta
            =\Lambda\big((A/B)^3+n(b/B)^3\big),\qquad
        \Lambda=\frac{\Delta(1-\omega)(Ng) B^3}{d^3\pi^k}.           \tag{1}
\]
Its coefficient \(\Lambda\) has fixed nonzero modulus.

At \(S\) it suffices to require \(A\) sufficiently close to
\(\pi^{k/3}\), and \(b\) sufficiently close to zero. These are
fixed precisions, since \(\pi\) is a unit and we target
\(Y/\pi^{k/3}\) near \(Y_p\). At \(p_0\) require \(A=1,b=0\)
modulo \(p_0\). The local choices of \(l\) from NormHeight
then apply. At \(p\in S_g\) require \(A=1,b=0\bmod p\) as well.
Then \(\eta\) is a unit in one component and has fixed positive
valuation \(j_p\) in the other. The equation
\[
               G(l,\eta)=H(l)-\Delta^3 Q(\eta)F(\eta W(l))=0
\]
reduces to \(H(l)=0\bmod p\). Take a simple root of \(H\) and
lift it for \(G\). Here \(W(l)\) is a unit in both components
and \(F(\eta W(l))\) is a unit, since \(F\) does not vanish on
either coordinate line except at zero. Thus \(v_p(H(l))=j_p\).
It suffices to impose \(l\) to precision \(p^{v_p(m)+j_p+1}\)
for the required integral congruence on \(h\), preserving all
these valuations.

Consequently the finite conditions on \(A,b\) are one class
modulo a fixed \(M_0\) supported on \(S\cup S_g\cup\{p_0\}\).
Write \(M\) for the product of the other distinct primes of \(m\).

## 2. A lattice bound for a rotating line

Let \(j=k/3\), so \(|\pi|^j=B\). For a fixed line
\(L_0\subset\mathbf C\) through zero with algebraic direction,
let \(L_j\) be its rotation by \(\pi^j/B\).
For \(1\le H_0\le B^\kappa\) with fixed \(0<\kappa<1\),
and every \(\varepsilon>0\), the Eisenstein lattice admits an
integral basis whose two vectors \(e\) satisfy
\[
                  |e|\ll B^\varepsilon H_0,\qquad
       \operatorname{dist}(e,L_j)\ll B^\varepsilon/H_0 .             \tag{2}
\]

Indeed there is no nonzero \(e\in I\) satisfying
\[
                 |e|\le B^{-\varepsilon} H_0,\qquad
        \operatorname{dist}(e,L_j)\le B^{-\varepsilon}/H_0
\]
for sufficiently large \(j\). Write
\(X_1+\omega X_2=e\bar\pi^j\) with integer \(X_1,X_2\).
At infinity take a real linear form with algebraic coefficients
measuring the signed distance to \(L_0\) and any fixed independent
real algebraic form in \(X_1,X_2\). Their product in absolute
value is \(O(B^{2-2\varepsilon})\). At \(p_0\) take the independent
forms \(X_1+\omega X_2,X_2\) with the embedding in which \(\bar\pi\)
is divisible by \(p_0\). Their product in \(p_0\)-adic absolute
value is at most \(p_0^{-j}=B^{-2}\).
The product over both places is \(O(B^{-2\varepsilon})\),
while \(\max|X_i|\ll B^{1+\kappa}\). The
[Subspace Theorem, Bilu, Theorem 2.3](https://arxiv.org/pdf/0907.2098#page=4)
puts all sufficiently large examples on finitely many rational
lines. On any such line write \((X_1,X_2)=q(v_1,v_2)\) for a
fixed primitive vector. The nonzero algebraic number
\(v_1+\omega v_2\) has fixed valuation at the specified embedding,
so \(v_{p_0}(q)\ge j-O(1)\). This gives \(|q|\gg B^2\), impossible.

Stretch the plane in the normal direction by \(H_0\) and contract
along the line by \(H_0\). The resulting lattice has fixed
covolume and shortest vector of length \(\gg B^{-\varepsilon}\)
by the preceding argument. This vector has bounded length by
the planar convex body theorem. It is primitive, so extend it
to a basis and reduce the other basis vector along the first.
The perpendicular component of the other vector is the covolume
divided by the first length. Its total length is thus
\(O(B^\varepsilon)\). Undoing the linear change gives (2).


## 3. Contact of order four

Take a fixed \(0<\delta<\min(1/100,\epsilon/300)\), and write
\[
       D=m^\delta,\qquad B\asymp m^{3\delta}T_m,\qquad
       \sigma=m^{3\delta}/B,\qquad t=\sigma^{8/15}.
\]
Use the least positive \(k\) divisible by six giving
\(B\ge m^{3\delta}T_m\). Thus \(\sigma\asymp1/T_m\), with
\(B\ll m\). We work first with large \(m\).

Choose a complex cube root \(a_*\) of \(U/\Lambda\). By (1)
we can take it to be a fixed nonzero algebraic number times
\(\pi^j/B\). The direction \(i a_*\) is one of those in
Section 2. On that direction we have the exact identity
\[
       P\big(U(1+i r)^3\big)
        =(1+r^2)^3(1-3r^2)=1-6r^4-8r^6-3r^8                      \tag{3}
\]
for real \(r\), since \(F(iU)=0\). Apply (2) with
\(H_0=\sigma^{-3/5}\), \(\kappa=3/5\), and
\(\varepsilon=\delta\). Select \(A\) in the resulting basis
by giving its two integer coordinates intervals of length \(D\),
centered at the real vector
\[
                    B a_*(1+\sigma^{8/5}).
\]
All choices have
\[
     A/B=a_*(1+\sigma^{8/5}+o(\sigma^{8/5})+i\,o(\sigma^{2/5}))
\]
with real little-oh terms, since \(D B^\delta/B\ll m^{-\delta}\sigma\).
Putting \(T_0=\Lambda(A/B)^3\), (3) and homogeneity now give
\[
      T_0=U+O(\sigma^{2/5}),\qquad
             c:=\frac{P(T_0)-1}{t^3}=9+o(1).                       \tag{4}
\]
We use the coordinate sieve of NormHeight to select \(A\)
from these intervals, with the polynomial conditions specified
in Sections 4 and 5 below. Those conditions are fixed before
\(A\) is selected.

## 4. An exact tangent direction for the last coefficient

Set \(b/B=t\tau\) temporarily with \(\tau\) a complex
variable. We need a zero of
\[
        G_*(\tau)=t^{-3}\big(P(T_0+\Lambda n t^3\tau^3)-1\big)
              =c+\operatorname{Re}(\alpha\tau^3)+O(t^3),             \tag{5}
\]
where \(\alpha\) represents the real linear form
\(w\mapsto dP_{T_0}(\Lambda n w)\) by its real part. Its modulus
is bounded above and away from zero since \(T_0\to U\) and
\(dP_U(U)=3\). The error in (5) holds with two derivatives
on fixed bounded sets by direct expansion.

There is a cone of directions of fixed positive aperture such
that every direction in it occurs as a tangent to \(G_*=0\)
at some \(|\tau_0|\asymp1\). In fact use the change
\(z'=(-\alpha/c)^{1/3}\tau\) and divide (5) by \(c\). The
resulting equation is \(1-\operatorname{Re}(z'^3)+O(t^3)=0\)
near \(z'=1\). In real coordinates \(z'=r+i s'\) the limiting
left side is \(1-r^3+3r(s')^2\), with \(r\)-derivative \(-3\)
at \((1,0)\). The implicit graph has first derivative zero
and second derivative two there. The interval of tangent
directions on a small fixed neighborhood therefore contains a
fixed cone around the vertical after small perturbations in
the twice continuously differentiable norm. The rotation in
the change of variables merely rotates this cone.

Here is the finite menu used **before** selecting \(A\).
Set
\[
                     L=\max\{1,(t/(\sigma M))^{1/3}\}.
\]
Choose finitely many primitive Eisenstein vectors \(u_0\) with
directions so dense that every cone as above contains one with
a fixed margin. Complete each to a fixed basis \(u_0,u'_0\)
of \(I\). Include the primes dividing any \(Q(u_0)\) in \(S\).
When \(L<D\), use this fixed menu. When \(L\ge D\), replace
each pair by the basis \(u=u'_0+k' u_0,\ u'=u_0\), where
\(L\le k'\le2L\) is integral and \(Q(u)\) prime to \(M\).
Indeed at most two classes of \(k'\bmod p\) are forbidden
at each \(p\mid M\), and inclusion-exclusion gives at least
\[
                  L\prod_{p\mid M}(1-2/p)-O(3^{\omega(M)})>0
\]
choices for large \(m\). Each direction changes by \(O(1/L)\).
Thus the finite menu consists of bases \(u,u'\) with
\[
         L/D\ll |u|\ll L,\qquad |u'|\ll1,\qquad (Q(u),M)=1.          \tag{6}
\]
The number of pairs is bounded independently of \(m\).
The initial menu needs only the fixed aperture from the
polynomial \(1-r^3+3r(s')^2\), so it does not depend on \(g\)
or the later choices.

Once \(A\) is selected, choose one of these bases with \(u\)
tangent at a root \(\tau_0\) from (5). In \(b=us+u'v\) center
the intervals of \(v,s\) at the coordinates of \(Bt\tau_0\)
in this basis, taking lengths \(D,D\sqrt M\), respectively.
All coordinates in this moving basis are bounded by a fixed
power of \(m\). With \(b/B=t\tau_0+\zeta\), we have
\[
       |\zeta|\ll \rho:=\sigma\sqrt M L,\qquad
       \operatorname{dist}(\zeta,\mathbf R u)\ll \sigma/L .
\]
For the second estimate use the fixed area of the basis,
which gives \(\operatorname{dist}(u',\mathbf R u)\ll1/|u|\),
and \(D/B=m^{-2\delta}\sigma\).

The differential of \(w\mapsto P(T_0+\Lambda n w^3)\)
at \(w=t\tau_0\) has size \(O(t^2)\) and vanishes on \(u\).
The second differential is \(O(t)\) there, and higher
derivatives are bounded on a fixed disk. Thus
\[
       P(\mathcal T)-1
          =O\left(t^2\sigma/L+t\rho^2+\rho^3\right)=O(1/m).          \tag{7}
\]
Indeed if \(L=(t/(\sigma M))^{1/3}\ge1\), the first two
bounds equal \(\sigma^{20/9}M^{1/3}\) and
\(\rho^3=t\sigma^2\sqrt M\). If \(L=1\) with
\(t\le\sigma M\), the first term is at most the second,
which is \(\sigma^{38/15}M\), and the third is
\(\sigma^3 M^{3/2}\). All three are controlled by the
definition of \(T_m\), since \(M\le R_m\). In particular
\(\rho=o(1)\), as used in the Taylor bound. We obtain
\(\mathcal T=U+O(\sigma^{2/5})\) by (1), (4), and
\((t+\rho)^3\ll t^3+1/m\).


## 5. The sieve in the varying bases

For each \(p\mid M\) and each basis in (6) use the nonzero
polynomial exclusion of
[NormHeight, Section 2](Dec29FXNormHeight.md#2-a-family-of-plane-curves-modulo-the-other-primes).
Here it is in the two coordinates of \(A\) and in \(v\).
Indeed in that argument take
\[
              P_j(s)=A_j^3+n(u_j s+u'_j v)^3
\]
at the two embeddings over \(\overline{\mathbf F}_p\).
The fixed scaling \(Ng\) modifies the two nonzero constants of
the curve, and both \(u_j\) are nonzero by (6). The all-zero
specialization still has the Eisenstein property and when
\(v\ne0\) the two cubics are nonproportional by their
\(s^2\)-coefficients relative to \(s^3\). The change to the
basis in (2) is invertible modulo every prime. The product
of the exclusions over the menu is thus a nonzero polynomial
over \(\mathbf F_p\) of uniformly bounded degree. Select the
two coordinates of \(A\) preserving nonvanishing as a
polynomial in \(v\), and the fixed class modulo \(M_0\), as
in [NormHeight, Section 4](Dec29FXNormHeight.md#4-selecting-points-in-the-intervals).
As usual \(S\) contains primes up to a fixed bound exceeding
twice the relevant degrees. Every interval of length \(D\)
has enough choices by inclusion-exclusion.

For the chosen pair \(u,u'\), write
\[
                 f(s)=N_{L/\mathbf Q}(A+\theta(us+u'v)).
\]
After \(A\) has been chosen this has nonzero discriminant in
\(s\) as a polynomial in \(v\). Indeed its six roots are
\[
                -u'_jv/u_j-A_j/(u_j\theta_i),\qquad
                        j=1,2,\quad \theta_i^3=n .
\]
The slopes differ for the two \(j\), and \(A\ne0\).
Thus the discriminant excludes boundedly many integer \(v\)'s.

At a prime \(p\mid Q(u)\) outside \(S\cup S_g\cup\{p_0\}\),
there is one further condition. The vector \(u\) is primitive,
so \(p\) is split in \(E\) and exactly one component of \(u\)
vanishes. Require that \(P_j(s)\) for this component be
nonzero. It is independent of \(s\) and forbids at most three
classes of \(v\bmod p\), since \(u'_j\ne0\) by the basis
condition. These primes are disjoint from those of \(M\).
The product of \(M\) with \(Q(u)\) has size at most a fixed
power of \(m\), so inclusion-exclusion still gives a choice
of \(v\) in its interval of length \(D\) retaining its local
class and meeting all exclusions.

Now \(\operatorname{Res}_s(f,f')\) is a nonzero integer of
size at most a fixed power of \(m\). At each prime of this
resultant outside \(S\cup S_g\cup\{p_0\}\) and not dividing \(M\),
avoid all roots of \(f(s)\bmod p\). There are at most six,
including when \(p\mid Q(u)\), by the condition just imposed.
The weighted progression estimate from NormHeight, equation
(7), applies unchanged with the modified curve at \(p\mid M\).
It gives a choice in the interval of length \(D\sqrt M\)
satisfying the required congruences at \(M\) with liftable
pencil parameter, and avoiding the indicated roots. Thus at
every remaining prime dividing the norm of \(A+\theta b\),
multiplication by \(A+\theta b\) has nullity one modulo \(p\).
Otherwise the determinant and its derivative would vanish
there, forcing the resultant to vanish modulo \(p\).

## 6. Finishing

We have \(|A|,|b|\ll B\), so the absolute norm is \(O(B^6)\)
and is nonzero by (1) and (7). Use
[NormHeight, Section 5](Dec29FXNormHeight.md#5-height-and-arithmetic-conditions)
for the final congruences and exact valuation sieve on the
pencil parameter \(l\). All additional fixed conditions at
\(S_g\) are as in Section 1. The progression step is
\(O(m B^{12})\), and
\[
                   Z_*^{1/6}/(mB^{12})
                          \gg m^{\epsilon/6-36\delta}.
\]
This gives \(l\asymp Z_*^{1/6}\), and the same integrality,
coprimality and local conclusions. At \(S_g\) in particular
the primes are split, \(h\) is a unit and \(X\) is a unit
in one component. Finally \(-X/z=\mathcal T+O(l^{-2})\),
\(-h/z=1/Q(\mathcal T)+O(l^{-2})\). The bound (7) gives
the asserted defect, and (4) together with Section 4 gives
the direction and size bounds. The finitely many smaller \(m\)
are handled by using fixed sufficiently large multiples and
enlarging constants, as in NormHeight.


## Lean coverage

[NormEqual](Dec29FXNormEqual.lean) checks the multiplication in
the Eisenstein coordinates, the quartic contact (3) in the
variable \(r=\pm\sqrt3\,s\) and its radial perturbation with
explicit bounds. [NormEqualScale](Dec29FXNormEqualScale.lean)
checks the inequalities on the exponents of the three terms
in (7), the endpoint scales and final progression length, and
the identity and inequality for converting scalar error into
the additive defect. Both files replayed with the printed
axiom lists contained in `propext`, `Classical.choice`, `Quot.sound`.
The Diophantine approximation, the root and tangent choices,
sieve, local-to-global construction and global theorem remain
paper proofs.
