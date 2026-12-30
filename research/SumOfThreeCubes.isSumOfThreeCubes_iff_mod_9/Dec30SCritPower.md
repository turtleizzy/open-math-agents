# A power interval with fourth-power logarithmic loss

This paper argument uses the [prime rank bound](Dec30SCritPrimes.md)
and the projection and recovery lemmas of [Surge](Dec30QCSurge.md).
The key new step is a mixed modulus built after two rational points
have been recovered. It eliminates a transition even when their
heights are too large to use the old affine plane congruence alone.

Let \(F(X)=\sum X_i^3,\ J(X)=(X_i^2)_i\), with maximum norms
and logarithms to base two. Suppose \(n\) is not a sum of three
signed integer cubes, and let \(T\) be a compatible row with
\[
 F(T(q))\equiv n\pmod {q^2},\qquad
 d\mid q\ \Rightarrow\ T(q)\equiv T(d)\pmod d,\qquad
                       \|T(q)\|\ll q^{4/3}.
\]
Fix a nonempty finite set \(S\) of active primes, meaning
that the local limits \(U_p=\lim_j T(p^j)\) are irrational on \(S\).
By the [local theorem](Dec30QCLocal.md), all but at most two odd
primes are active, and \(J(U_p)\) has rationally independent entries
at every active prime.

**Theorem.** For each \(1<\alpha<5/4\) there is \(C>0\) and there
are arbitrarily large \(X\) such that simultaneously at every
\(q\in[X,X^\alpha]\) supported on \(S\),
\[
        0\ne u\in\mathbb Z^3,\quad u\equiv xJ(T(q))\bmod q
          \quad\Longrightarrow\quad
                 q^2\le C(\log X)^4\|u\|^3.                         \tag{1}
\]
In particular this strengthens the earlier
[logarithmic windows](Dec30SCritLog.md) and their power-loss
predecessors on fixed finite active supports.

An observation is a vector \(u\) as on the left of (1), at modulus
\(q\). Write \(d(u,q)=q^2/\|u\|^3\),
\(a_u=u\cdot T(q)\) and \(G_u=(u,a_u)\). For a rational point
\(P/E\) of level \(n\), write
\[
                      G(P,E)=(J(P),nE^2).
\]
The equations represented by these augmented vectors have the
last entry on the right side. For \(t\) large, all observations
with \(q\le2^t,\ d(u,q)\ge C_*t^4\) together have augmented rank
at most two, by [the prime argument](Dec30SCritPrimes.md).
Also the line of two independent such observations contains no
rational tangent point of height at most \(2^t\). Fix the constant
\(C_*\) for both statements.

## Producing a small old ray

Assume (1) is false, and take an integer \(k\to\infty\). For each
\(k\) and every sufficiently large integer \(s\), choose one test,
an observation at a supported modulus with
\[
                    2^s\le q\le2^{\alpha s},\qquad
                               d(u,q)>k^{10}s^4.                       \tag{2}
\]
For arbitrarily large integers \(a\) the tests with
\(a\le s\le ka\) are all parallel. Indeed if every such interval
eventually had an independent pair, the rank bound with parameter
\(2k(a+1)\) would make the normal planes spanned by consecutive
pairs equal. This would give one nonzero fixed \(L\) perpendicular
to every late test. But [plane_cap](Dec30QCBandPlane.lean) gives
\(q\ll_L\|u\|\) for any such observation on the fixed support.
Here \(k^{10}\) exceeds \(C_*(4k)^4\) for all sufficiently large \(k\).

Choose such \(a\ge k\). Let \(N\) be primitive on this common ray.
Write \(W=nN\) and \(r\) for its [last modulus](Dec30QCRimLast.lean),
the largest supported modulus where \(W\) is an observation.
Every supported observation parallel to \(W\) satisfies
\(q\le r\|u\|\) by content cancellation. In particular
\(r\ge2^{ka/3}\) by the test at \(ka\), whereas
\(\log\|W\|=O(a)\) by the test at \(a\). Thus with \(t=\log r\)
we have
\[
              \|W\|=r^{o(1)},\qquad |a_W|=r^{o(1)}
                      \ \text{or } a_W=0.                           \tag{3}
\]
The charge estimate is [charge_upper](Dec30QCBandUpper.lean),
which gives \(|a_u|\ll\|u\|^3\) at every supported modulus.
All small-order terms below are as \(k\to\infty\) with \(S,\alpha\)
fixed. All orders of growth can depend on the given row.

There is a reduced rational point \(A/D\) of height \(r^{o(1)}\)
with
\[
                  F(A)=nD^3,\qquad G_W=\mu G(A,D),
                  \qquad 0\ne\mu\in\mathbb Z,\quad \mu\mid n .
                                                                    \tag{4}
\]
For clarity, choose \(s_0\in S\) with
\(s_0^{v_{s_0}(r)}\ge r^{1/|S|}\), and take
\(j=v_{s_0}(r)-v_{s_0}(n)\).
At \(T(s_0^j)\) the primitive \(N\) tracks the gradient, meaning its
cross product with that gradient vanishes modulo \(s_0^j\).
Its charge equals \(a_W/n\) by compatibility, since both charges
are \(r^{o(1)}\) in absolute value by the charge bound for \(nN\).
Contracting the tracking congruence with \(T(s_0^j)\) gives
\[
 nN\equiv (a_W/n) J(T(s_0^j))\pmod{s_0^j}.
\]
No entry of \(N\) vanishes and no two are equal by plane_cap.
Thus [Guide.recover and Point.height](Dec30QCLocalPoint.lean)
apply, since the coefficients have logarithmic height \(o(t)\)
and \(j\log s_0\gg_S t\). In particular \(J(A)=cN\) with \(c\mid n\)
and \(N\cdot A=D a_W/n\). Contract with \(A\) to get (4)
with \(\mu=n/c\).

## A second independent observation and a projected run

Put \(v=2\alpha\), \(\eta=(5/2-v)/10>0\).
Take the test \(V\) at \(s=\lceil3t\rceil+1\). Its modulus exceeds
\(r^3\), so it is independent of \(W\). We have
\[
       \|V\|\le r^{v+o(1)},\quad |a_V|\le r^{3v+o(1)},\quad
                L=W\times V,\quad H=\|L\|\le r^{v+o(1)} .
\]
Also \(F(L)\ne0\) by Fermat's theorem for cubes, since no two
entries of \(W\) are equal. In all remaining applications of the
rank and tangent bounds use the single parameter \(2kt\).
An observation meeting these bounds is called eligible below.

Take a further test at \(s=\lceil kt\rceil\). It and \(W,V\)
are eligible. Rank makes its normal perpendicular to \(L\).
For some \(p\in S\) there is then \(J_0\) with
\[
         p^{J_0}\mid L\cdot J(U_p),\qquad
                        J_0\log p\ge kt/(3|S|).                       \tag{5}
\]
Indeed for any nonzero entry \(u_i\) of that normal,
\(q\mid u_i L\cdot J(T(q))\). Remove \(\gcd(q,u_i)\)
and take a largest prime power of what remains, using
\(q/\|u\|\ge q^{1/3}\).

Let \(j_0,j_1\) be the least integers with
\[
              p^{j_0}\ge r^{3v+\eta},\qquad
              p^{j_1}\ge r^{k/(10|S|)} .
\]
For every \(j_0\le j\le j_1\), use
[sharp projection](Dec30QCSurgeProjected.lean) at (5) to obtain
an observation \(u_j\) at \(p^j\) with
\[
        \|u_j\|\ll_{n,S}(Hp^j)^{1/2},\qquad
               d(u_j,p^j)\gg_{n,S}(p^j/H^3)^{1/2}.                 \tag{6}
\]
Indeed \(h=\lceil\log_p H\rceil\) satisfies
\(3h\le j,\ j+h\le J_0\). Multiply the vector of that lemma by
\(n\) to get a scalar multiple of the gradient modulo \(p^j\).
The lower bound \(r^{\eta/2-o(1)}\) for the ratio gives eligibility.
All these vectors are independent of \(W\) by maximality at \(r\).

A change means successive independent \(u_{j-1},u_j\). At a change
the point \(T(p^j)\) lies on both affine planes of \(W,V\).
Indeed [one-step comparison](Dec30QCBandStep.lean) preserves the
charge of \(u_{j-1}\) and rank then applies to the two independent
observations. There can be **no change** at \(p^j\ge r^{2000}\).
Here are details of the height check. The line has parametrization
\((B+xL)/z\) with \(z\) a nonzero entry of \(L\), \(x\) the
corresponding coordinate, and \(B\) given by Cramer's rule.
The entries of \(B,L,z\) have size at most \(r^{30}\) for large \(k\).
The cubic
\[
                         f(x)=F(B+xL)-nz^3
\]
and its derivative thus vanish modulo \(p^j\) at the corresponding
coordinate of \(T(p^j)\), by (5). The discriminant is divisible
by \(p^j\), as seen by translating to that argument. Its size is
less than \(r^{500}\), so it is zero. The multiple root is rational
of height below \(r^{250}\) by the ordinary cubic formula for a
repeated root. This gives a rational tangent point on the line
of height less than \(r^{300}<2^{2kt}\), impossible.

## The new rational point

Let \(i\) start the final run of parallel vectors through \(j_1\).
Then \(p^i\le r^{2001}\). Let \(N'\) be primitive on this ray.
Cancelling the content of \(u_{j_1}\) shows that \(N'\) tracks
the gradient through depth \(j_*=\lfloor j_1/3\rfloor\).
For \(i\le j\le j_*\), \(nN'\) is an observation at \(p^j\) with
ratio at least \(d(u_i,p^i)/|n|^3\). One-step comparison gives
\(N'\cdot T(p^{j_*})=N'\cdot T(p^i)\). The recovery argument
for (4) now applies with logarithmic coefficients \(O(t)\),
since \(j_*\log p\gg_S kt\). It gives a reduced rational point
\(P/E\) satisfying
\[
 \begin{gathered}
  F(P)=nE^3,\quad E\ne0,\quad
  J(P)\parallel N',\quad N'\cdot P=E N'\cdot T(p^i),\\
  \max(\|P\|,|E|)\ll_n\|N'\|^{1/2}\ll_{n,S}(Hp^i)^{1/4},\qquad
                 P\equiv E U_p\pmod{p^{\lfloor j_*/2\rfloor}} .
                                                                    \tag{7}
 \end{gathered}
\]
In particular \(E\) is a unit at \(p\) by reduction. In the recovery,
plane_cap applied at \(p^{j_*}\) rules out zero entries of \(N'\).
The retained precision in (7) is possible because the height cost
is \(O(t)\) digits, compared with \(\gg_S kt\) available.
Also \(G(P,E)\) lies in the rational span of \(G_W,G_V\), by rank
on \(u_i\) and its exact charge in (7).

Write \(\Delta=W\cdot P-Ea_W\). It is nonzero. Otherwise \(P/E\)
lies on both planes of \(W,u_i\), hence also on that of \(V\).
Moreover \(L\cdot J(P)=0\) by rank, and the height in (7) is
\(r^{O(1)}\), contradicting the tangent bound. If \(i>j_0\) there
was a change at \(i\), hence \(p^i\mid\Delta\) by (7). But
\[
             |\Delta|\le r^{o(1)}(Hp^i)^{1/4}=o(p^i).
\]
It follows that \(i=j_0\).

Let \(p^e\Vert r\), allowing \(e=0\), and set
\[
     \rho=\log_r p^e,\qquad r_0=r/p^e,\qquad \xi=\log_r\|P\|.
\]
Using the successive [transfer steps](Dec30QCBandStep.lean) at
\(W,r\) through the largest \(p^\ell\) at most
\(c_S r^2/\|W\|^3\), we have \(W\cdot T(rp^\ell)=a_W\)
for a fixed sufficiently small \(c_S>0\).
Thus \(p^{e+\ell}\mid\Delta\) by (7) and compatibility.
Since \(|E|\ll_n\|P\|\), we conclude
\[
 \begin{split}
    &|\Delta|\le r^{\xi+o(1)},\qquad
              p^{\nu_p(\Delta)}\ge r^{2+\rho-o(1)},\\
    &2+\rho-o(1)\le \xi\le v+\eta/4+o(1)<5/2 .                     \tag{8}
 \end{split}
\]
The upper bound for \(\xi\) uses \(i=j_0\) in (7).

## Content of the two augmented normals

Let \(\Gamma\) be the positive gcd of all two-by-two minors of
\(G_W,G(P,E)\). They are independent since \(W,u_i\) are.
We claim
\[
                           \Gamma\le r^{\xi-2+o(1)}.                 \tag{9}
\]
In the minors involving the last entry, contract the three
differences \(nE^2 W_j-a_W P_j^2\) with \(P\).
This gives \(\Gamma\mid n E^2\Delta\).
Since \(P,E\) are reduced, \(\gcd(\Gamma,E^2)\mid a_W\), by choosing
a unit entry of \(P\) at each prime of \(E\).
Here \(a_W=\mu nD^2\ne0\) by (4).
Consequently \(\Gamma\mid n a_W\Delta\).

Put \(j=\nu_p(\Gamma)\). Since \(\Gamma\) is polynomial in \(r\),
(7) gives \(p^j\mid W\times J(U_p)\). Contract with \(U_p\)
and divide by \(n\), using \(W=nN\), to see that \(W\) is an
observation at \(p^{\max(0,j-\nu_p(n))}\). This prime power must
divide \(r\), since the lcm of two supported moduli admitting the
same vector also admits it by CRT. Therefore the \(p\)-part of
\(\Gamma\) is at most \(|n|p^e\), while the other part is at most
\(r^{\xi-2-\rho+o(1)}\) by (8). This proves (9).

Take a primitive relation
\[
                cG(P,E)=aG_W+bG_V,\qquad c b\ne0 .                 \tag{10}
\]
Then
\[
 \begin{gathered}
        |b|\le r^{\xi-2+o(1)},\qquad |c|\le r^{v-2+o(1)},\\
               r^{2\xi-o(1)}\le |a|\le r^{2\xi+v-2+o(1)} .         \tag{11}
 \end{gathered}
\]
Indeed \(\gcd(b,c)\) divides the content of \(G_W\), hence divides
\(|n|\). Wedging (10) with \(G_W\) gives \(b\mid c\Gamma\), proving
the first bound. For the spatial cross product we claim
\(\|W\times J(P)\|\ge\|P\|\). Take an index \(h\) with maximal
\(|P_h|\). Since all \(A_j\ne0\) and the two directions are
independent, for some \(j\)
\[
                 A_j^2P_h^2-A_h^2P_j^2\ne0.
\]
Factoring into two integer factors, one has size at least
\(|A_jP_h|\) and the other at least one. Use (4).
The spatial cross product of (10) with \(W\) now gives the bound
on \(c\). For the estimates on \(a\) use the first three coordinates
in (10), \(\|J(P)\|=r^{2\xi}\), (3), and
\(|b|\|V\|\le r^{\xi-2+v+o(1)}=o(r^{2\xi})\) by (8).

## A mixed modulus forces exact proportionality

Put \(\tau=15/2-3\eta\) and let \(B\) be the least power of \(p\)
with \(r_0 B\ge r^\tau\). Thus \(B=r^{\tau-1+\rho+o(1)}\).
There are integers \(m,l\), not both zero, with
\[
 \begin{gathered}
       |m|\le r^{5-3\eta},\qquad
       |l|\le r^{5-3\eta-(1-\rho)-v},\\
            (m,r_0l)\equiv z(a,b)\pmod B
                         \quad\text{for some integer }z.             \tag{12}
 \end{gathered}
\]
Indeed \(\gcd(a,b)\) divides the content of \(G(P,E)\) by (10)
and primitivity, and this content divides \(|n|\) by reduction.
Thus the subgroup generated by \((a,b)\) has index at most
\(|n|B\) in \((\mathbb Z/B)^2\). Label nonnegative pairs in
the box by cosets of this subgroup after multiplying their second
entry by \(r_0\). The sum of the two box exponents is
\(6.5+4\eta+\rho\), exceeding the exponent of \(B\) by
\(7\eta-o(1)\). A difference gives (12).

Take \(q=r_0B\), \(u=mW+r_0lV\ne0\). Modulo \(r_0\) this is a
multiple of \(W\). Modulo \(B\) it is a multiple of \(J(P)\)
by (10), (12), thus a multiple of \(J(T(q))\) by (7).
These moduli are coprime. Moreover
\[
               \|u\|\le r^{5-3\eta+o(1)},\qquad
                         d(u,q)\ge r^{3\eta-o(1)}.
\]
The observation is eligible at parameter \(2kt\).
Rank gives \(u\cdot T(q)=ma_W+r_0 l a_V\).

By (7) we have \(P\equiv E T(q)\bmod B\).
The level at \(T(q)\) and \(F(P)=nE^3\) imply by Taylor expansion
that \(B^2\mid3u\cdot(P-E T(q))\), because \(u\) is a multiple of
\(J(P)\) modulo \(B\). Multiplication by \(b\) and (10) give
\[
                      B^2\mid3(bm-a r_0l)\Delta.                    \tag{13}
\]
The absolute value on the right is at most
\(r^{3\xi+3-3\eta+o(1)}\) by (8), (11) and (12).
This is \(o(B^2)\), since \(\xi<5/2,\ 0<\eta<1/20\) and
\(2\log_r B\ge13-6\eta\).
Hence \(bm=a r_0l\). We must have \(l\ne0\), so (11) gives
\[
             |m|\ge r_0|a/b|\ge r^{3+\xi-\rho-o(1)}
                             \ge r^{5-o(1)}
\]
by (8). This contradicts (12), proving (1).

## Verification scope

The proof uses earlier Lean lemmas as mathematical inputs, the paper
proof of the prime criterion, and new arguments above. The theorem
in this note has not been checked in Lean. Its hypothesis still
requires a critical row at all moduli. The theorem does not give the
existence of such a row or a solution for general admissible levels.

## Extension to arbitrary extra factors

In fact (1) holds simultaneously for all
\[
 q=Q R\in[X,X^\alpha],\qquad
 Q\text{ supported on }S,\qquad R\le q^\delta,
          \qquad 0\le\delta<1/3-4\alpha/15 .
\]
The factors may share primes. This allows every multiplier in an
interval of polynomial length at a base modulus supported on \(S\).

Here are the changes. Put \(\gamma=1/3-\delta\),
\(v=2\alpha/(3\gamma)<5/2\), \(\eta=(5/2-v)/10\).
A fixed plane perpendicular to \(L\) containing all late tests
still contradicts plane_cap at the supported part \(Q\), since
\(Q/\|u\|\ge q^\gamma\). Similarly the last supported modulus
\(r\) for \(W\) still has \(r\ge 2^{\gamma ka}\).
Now take \(V\) at \(s=\lceil t/\gamma\rceil+1\), ensuring
independence by \(Q/\|V\|>r\).
Use the crude bound \(|a_V|\ll q^2\le r^{3v+o(1)}\).
In (5) obtain \(J_0\log p\ge\gamma kt/|S|\) from the supported
part of the last test, still more than required since
\(\gamma>4/15\). Every other observation in the argument is at
a supported modulus by construction, and the unrestricted rank
result applies throughout. These are the only changes.
