# Common root numbers and small gcds on balanced rows

This strengthens [the norm-pencil theorem](Dec29AGIPencil.md). Keep its
notation \(Q,F,E,I,L,N\), its signed noncube admissible level \(n\), and
its nonzero complex number \(\xi\). Put \(D_*=n-z^3\), reserving \(D\)
without subscript for the polynomial in section 1 of that proof.

**Theorem.** Choose any real \(\gamma>150\) and either sign
\(\varepsilon\in\{1,-1\}\). There is a finite set \(S\) of rational
primes such that for every positive integer \(m\) there are integers
\(z,h,x,y\), \(X=x+\omega y\), with
\[
 D_*=hQ(X),\qquad h\equiv F(X)\pmod m,\qquad X/(1-\omega)\in N L^\times,
\]
\[
 |z|\asymp m^\gamma,\quad X/z=-\xi+O(1/m),\quad h/z=-1/Q(\xi)+O(1/m),
 \quad \gcd(x,y)+\gcd(h,Q(X))\ll1 .
\]
The implicit constants are independent of \(m\). All prime factors
of \(D_*\) outside \(S\) split completely in \(L\). At every prime,
\(u^3+v^3=D_*\) has an integral local solution.
The two elliptic curves
\[
     C_{D_*}:u^3+v^3=D_*,\qquad C_{D_*^2}:u^3+v^3=D_*^2
\]
have the **same prescribed root number** \(\varepsilon\). One may
also force \(v_p(D_*)=2\) at any finite list of sufficiently large
primes \(p\equiv23\bmod24\), enlarging \(S\) and the constants.

In particular take \(\varepsilon=-1\). Using the external
[rank theorem over the rationals](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/386.md),
both curves have positive odd rank, so there are infinitely many
rational pairs on each. The reported rank theorem is needed here
only for this rank conclusion, since sign \(-1\) forces odd analytic
rank by the functional equation. The integral local assertion
concerns \(D_*\), without squaring.

For \(Q(\xi)F(\xi)=1\), these same rows have
\(h-F(X)\in m\mathbf Z\) with \(|h-F(X)|\ll |z|/m\).
The rank conclusion does not provide an integral pair. Nor does
the defect bound force the defect to vanish.

The proof modifies the [earlier construction](Dec29AGIPencil.md).
The [Lean file](Dec29AGISwitch.lean) checks the norm identity,
exceptional-prime restriction and quartic separability calculation
in the parameter choice. It does not formalize the sieve or the
external theorems used below.

## An improved estimate for the sieve

Use \(\mathcal A=I[\theta]\), with basis starting at 1, and the box,
size \(B\), side \(R\), and modulus \(M_0m\) from sections 2 and 5
of the earlier proof. Write \(L_0=R/(M_0 m)\). For any fixed
\(\delta>0\), the same conclusion holds for \(L_0\ge B^\delta\)
and sufficiently large \(B\), even if we avoid all elements
whose multiplication map has nullity at least two modulo any
\(p\nmid3nM_0 m\). This rules out both the previous nonsplit-prime
problem and vanishing in two components of a split prime.

For \(p\le L_0\), the excluded set is a union of a bounded number of
linear spaces of codimension at least two. Each such space costs
\(O(L_0^6/p^2)\) by counting residue classes. For a fixed small-prime
cutoff use CRT as before, with positive lower density independent
of that cutoff since the local losses are summable and 1 is always
allowed.

For \(p>L_0\) write the element as \(b+Y'\), where \(Y'\) uses
the last five coordinates only. The monic polynomial
\[
      f_{Y'}(b)=N_{L/\mathbf Q}(b+Y')
\]
has degree six and integer coefficients. The excluded residues give
a multiple root, by nullity of the multiplication map (or the finite
field decomposition). Its discriminant as a polynomial in the five
coordinates of \(Y'\) is nonzero. Indeed a primitive element for
\(L/\mathbf Q\) can be scaled into \(\mathcal A\) and its scalar
part subtracted without identifying any two conjugates.
On the chosen grid the discriminant vanishes at \(O(L_0^4)\) values
of \(Y'\), by induction on the number of coordinates and the
one-variable root bound. This costs \(O(L_0^5)\) points. At all
other \(Y'\) the discriminant is a nonzero integer of size \(O(B^c)\)
for fixed \(c\), so at most \(O_\delta(1)\) primes greater than
\(L_0\) divide it. For each such prime there are at most six
residues for \(b\), each met \(O(1)\) times. Thus the whole
large-prime loss is \(O_\delta(L_0^5)\). This proves the estimate.

## Exceptional inert primes

Reserve an extra large prime \(p\equiv23\bmod24\) outside the list
in the theorem, using Dirichlet's theorem. Require all primes of this
type under consideration to avoid \(n\) and the finitely many
exceptions specified below. We first arrange simultaneously that
\[
                        8T^2+20T-1=0\bmod p,\qquad T=nt^3.          \tag{1}
\]
There are two roots as 3 is a square modulo \(p\). Neither root is
\(0,1,-1,-2\). Their product \(-1/8\) is a nonsquare, so one
root is a nonsquare.

At any such prime \(p\), \(t,\Delta,T,1\pm T\) are units. For
\(l\equiv p\bmod p^2\) the polynomials in the norm pencil give
\[
 p\mid U,\quad V/p\equiv54T(T+2)\not\equiv0\bmod p,\quad H\equiv27\bmod p .
\]
Since \(-3\) is a nonsquare, \(v_p(Q(W))=2\) and therefore
\(v_p(D_*)=2\). Alternatively, since \(p>18\), choose \(l\bmod p\)
avoiding the roots of \(HQ(W)\) to get \(v_p(D_*)=0\).
Use valuation two for the prescribed list. At the extra prime
we defer this choice.

## Simultaneous parameter choice

Put \(e=v_3(n)\). When \(3\mid e\), use \(t=-3/(nq^2)\) as in the
earlier proof with \(q=6^4 q_1\). Choose \(q_1\) prime to \(6\cdot7n\)
and choose its unit residues at the exceptional inert primes so
that \(T=-27/(n^2 q^6)\) is the nonsquare root in (1). This is
possible since sixth powers are the squares at these primes.
Extra prime factors of \(q_1\) cause \(v_p(t)<0\) and \(z_0\equiv0\)
there, allowed by the earlier local proof. At 3 one has
\(v_3(z_0)=e+7\), so \(v_3(D_*)=e\) locally.

Suppose \(3\nmid e\), and write
\[
            M=3^e,\qquad a=n/M,\qquad A=a^2 .
\]
Use the following version of the second construction in section 3
of the earlier proof. Take a large prime \(K\) splitting completely
in \(L\), with \(K\equiv1\bmod3\), \(K\equiv-M/3\bmod A\).
We can also impose any unit residues at the exceptional inert primes.
Indeed \(L/\mathbf Q\) has Galois group \(S_3\), so its intersection
with a cyclotomic field whose conductor is divisible by 3 is exactly
\(E\). The automorphism on that cyclotomic field specified by our
congruences fixes \(E\) and therefore extends to an automorphism
fixing \(L\). Apply the [Chebotarev theorem](https://math.mit.edu/classes/18.785/2021fa/LectureNotes28.pdf#page=6)
to the compositum.

For \(v\equiv1\bmod3\) set
\[
 w=(v^3+3v^2-1)/3-(K+M/3)/A .
\]
Keep \(r=v(v+1), Z_0,C_0,C_1, V_0=-Z_0/K\) and \(t=1/(aV_0)\)
from the earlier proof, giving \(T=M/(A V_0^3)\).
The identities now give
\[
 Q(C_0+\omega C_1)=-A Z_0^3-MK^3 .
\]
As before, at any inert prime \(p>3\) dividing this norm we have
\(p\nmid AK\), \(C_0=C_1=0\), and with \(s=Z_0/K\) we obtain
\[
 As^3=-M,\qquad M(2v+1)=(M-K)s,\qquad
 (K^2-6MK-3M^2)^3+27M^4 A^2=0\bmod p .
\]
These are **form** and **constraint** in Switch.
Avoid the at most one bad \(v\) at each of the finitely many possible
primes. Also keep \(Z_0\) nonzero at \(K\) and at 7 when \(7\nmid A\).
The degree-six argument is unchanged.

Here is why the required choices of \(v,K\) modulo the exceptional
inert primes can be made first. Fix a root \(T_*\) in (1). There is
a unique \(V_*\ne0\) with \(AV_*^3=M/T_*\) since cubing is bijective.
We want \(Z_0+K V_*=0\bmod p\). With
\[
 b=[A(v^3+3v^2-1)-M]/3,\quad L'=A(2v+1+V_*-r)+2b,\quad
 C'=A^2r^2-Arb+b^2
\]
this is the quadratic \(-K^2+L'K-C'=0\).
Writing \(u=2v+1\), its discriminant is
\[
 -A\,G(u)/48,\qquad
 G(u)=A(u^2+3)^2-8A V_* u(u^2+3)-48 A V_*^2+64M(V_*+u).
\]
The two computations are **quadratic** and **discriminant** in Switch.
At a common zero of \(G,G'\), subtraction of \((V_*+u)G'\)
from \(G\) gives
\[
           -3A(u-1)(u+1)(u^2-4V_*u+3-8V_*^2)=0 .
\]
For \(u=\pm1\) the derivative forces \(3A V_*\mp A=4M\).
In the remaining case it forces \(AV_*^3=M\). See **separable**.
The latter contradicts \(T_*\ne1\), and the former is impossible
at sufficiently large primes. Indeed substituting either fixed
rational number \(V_*=(4M\pm A)/(3A)\) into
\(8M^2+20M A V_*^3-A^2 V_*^6\) gives a nonzero rational value
since \(8T^2+20T-1\) has no rational root.

Thus \(Y^2=-A\,G(u)/48\) is a separable quartic model of a genus-one
curve. By the [Hasse–Weil bound](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ArithHypKurven-SS2019/Skript-ArithHypCurves-pub-screen.pdf#page=15),
for sufficiently large \(p\) there is an affine point with \(C'\ne0\),
excluding at most two points at infinity and at most twelve points
over the roots of the degree-six polynomial \(C'\).
This gives \(v\) and a nonzero \(K\bmod p\). At that pair our norm is
\(K^3(AV_*^3-M)\ne0\), so this residue of \(v\) avoids every bad
case considered above. The simultaneous choices follow by
Chebotarev for \(K\), then CRT for \(v\).

## Local choices and signs

Still in the case \(3\nmid e\), we have \(V_0\equiv1\bmod3\), since
\(r\equiv2\) and \(w\equiv-1\) for \(e=1\), \(w\equiv0\)
otherwise. The parity calculation at 2 is unchanged since \(M/3\)
is odd. At the other primes the proof from sections 3–4 applies
without change. In particular where \(t\) is a unit and \(T\equiv1\)
at a prime greater than 3, that prime splits in \(E\) by the
norm avoidance. At 3 the value \(z_0\) is a unit, congruent to \(a\)
modulo 3. Thus \(v_3(D_*)=0\).

At \(e=1\) the earlier local choice works. For \(e\ge2\)
with \(3\nmid e\), the local pair \(x,y\) needs a modification at 3.
Choose \(y=3j\), then \(x^3=n-z^3-y^3\), possible since the right
side is \(\pm1\bmod9\). We have \(x\equiv-z\bmod3\) independently
of \(j\). Up to a rational unit and \(J\), the ratio
\((x+\omega y)/(1-\omega)\) equals \(1+J b\) with
\[
           b=(y-x)/(x+y)\equiv -1+6j/x\bmod9 .
\]
Take \(u^3=3d\) generating the same extension as \(\theta\) over
\(E_3\), with \(d=a\) for \(e\equiv1\bmod3\) and \(d=a^2\)
for \(e\equiv2\bmod3\), by the rescaling in section 4.
Choose \(j\bmod3\) so \(b\equiv-d^2\bmod9\). Since
\(N(1-u^2/J)=1-Jd^2\), the ratio is a relative norm as required.

Enlarge \(S\) from section 5 to include all exceptional inert primes
and every prime of bad reduction of the degree-eighteen squarefree
polynomial \(HQ(W)\). For \(p\notin S\) inert in \(E\), neither
\(H\) nor \(Q(W)\) can vanish modulo \(p\) at any integral input.
The first would exhibit a square root of \(-3\); the second
would require a multiple root. Thus each \(p\notin S\) dividing
\(D_*\) splits in \(E\) and has \(z^3\equiv n\bmod p\), giving
complete splitting in \(L\).

At each \(p\in S\), impose enough fixed extra precision on \(l\)
to keep \(v_p(D_*)\) fixed at the value corresponding to the chosen
\(l_p\), and retain the residue of \(3^{-v_3(D_*)}D_*\bmod9\).
All local integral pair conditions are then retained, taking
extra precision as needed. This follows either by the explicit choices
in section 4 or by openness at a nonzero local summand. Outside \(S\)
the two-cubes lemma and lifting from section 4 always apply.

Write \(\mu\) for the positive cube-free part of \(|D_*|\).
We have \(3\nmid\mu\) because \(3\mid v_3(D_*)\) in both cases.
By [Kezuka, Proposition 4.1](https://arxiv.org/pdf/2110.05521#page=13),
the common root number of \(C_{D_*}\) and \(C_{D_*^2}\) is
\[
     (-1)^{r(\mu)-t(\mu)-1},\qquad
     r(\mu)=\#\{p\mid\mu:p\equiv2\bmod3\},\quad
     t(\mu)=\mathbf1_{\mu\equiv\pm1\bmod9}.
\]
Indeed the two cube-free parts have the same prime support, and
squaring a unit modulo 9 preserves membership in \(\{\pm1\}\)
in both directions. Removing any unit cube has the same property.
All of \(t(\mu)\) and the contributions to \(r(\mu)\) except that
of the reserved inert prime are fixed. Choosing the reserved
valuation between 0 and 2 gives the desired sign.

## Final sieve and gcd control

Choose \(\beta>0\) with \(150+72\beta<\gamma\). Run sections 5–6
of the earlier proof with \(B\asymp m^{2+\beta}\), taking the
least allowed exponent with \(B\ge C_0m^{2+\beta}\) for a sufficiently
large fixed \(C_0\). Now \(L_0\gg m^\beta\), so the improved sieve
applies with any fixed \(0<\delta<\beta/(2+\beta)\).

At each new prime \(p\notin S\cup\{p_0\}\) of
\(j_p=v_p(Q(NY))>0\), change the divisibility \(p^{j_p}\mid H(l)\)
to **exact** divisibility \(v_p(H(l))=j_p\). The progression constructed
in section 6 has step of \(p\)-valuation exactly \(j_p\) there.
Since the chosen root of \(H\) is simple, the change forbids
one residue class modulo \(p\) of the progression index.

The original step is \(O(m B^{12})=O(m^{25+12\beta})\).
The interval \([m^{\gamma/6},2m^{\gamma/6}]\) therefore permits
a power of \(m\) many consecutive indices for large \(m\).
The number \(r_0\) of forbidden classes is
\(O(\log m/\log\log m)\), since the product of the different
primes is \(O(B^6)\) and is at least \(r_0!\).
In any interval of \(J_0\) indices, inclusion-exclusion gives
at least \(J_0 2^{-r_0}-2^{r_0}\) choices. This is positive for
the stated interval for large \(m\). For finitely many small \(m\)
one can use a further CRT and enlarge the comparison constants.
The leading terms then give the required size and real estimates.

For these new primes \(h\) is a unit by exact divisibility,
\(W\) is a unit at both components by separability, and the
sieve ensures \(NY\) has nonzero reduction in at least one
component of \(I\) since \(Y\) vanishes in at most one of the six
components. Thus \(p\nmid\gcd(x,y)\). At \(p_0\) both components
of \(X\) are units by the imposed precision there.
At remaining primes outside \(S\), the scaling is a unit and
separability of \(HQ(W)\) gives both coprimalities.
Inside \(S\) both gcds divide \(D_*\), whose valuations are fixed.
This completes the proof.
