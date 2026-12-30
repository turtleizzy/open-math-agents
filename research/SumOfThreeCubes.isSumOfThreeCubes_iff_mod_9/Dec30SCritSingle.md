# Polynomial multiplier windows from one active prime

This is the version of [the power-window argument](Dec30SCritPower.md)
needed for the [squarefree multiplier tail](Dec30SCritTail.md).
It uses the earlier Lean-verified rank and tangent lemmas. Neither
the prime-set criterion nor the two-center mixed construction is
required when the main support consists of a single prime.
In this note all logarithms are to base two and norms are maximum norms.

Assume the integer \(n\) has no representation as a sum of three cubes
and a row \(T\) satisfies
\[
  F(T(q))\equiv n\pmod {q^2},\qquad
  d\mid q\Rightarrow T(q)\equiv T(d)\pmod d,\qquad
  \|T(q)\|\ll q^{4/3},\qquad
               F(X)=\sum X_i^3,\quad J(X)=(X_i^2)_i.
\]
Let \(p\nmid 3n\) be a fixed prime with irrational
\(U=\lim_j T(p^j)\in\mathbb Z_p^3\).
Such primes exist by the [three-prime theorem](Dec30QCTunnel.md),
and the coordinates of \(J(U)\) are rationally independent by the
[local criterion](Dec30QCLocal.md).

**Theorem.** There are arbitrarily large integers \(s\) such that
simultaneously at all positive integers \(q\) with
\[
              2^s\le q\le 2^{1.01s},\qquad p^{\nu_p(q)}\ge q^{0.99}
\]
every nonzero \(u\in\mathbb Z^3\) with
\(u\equiv xJ(T(q))\bmod q\) for some integer \(x\) satisfies
\[
                     q^2<s^{10^7}\|u\|^3.
\]

## The two existing obstructions

Call such a nonzero vector an observation at \(q\), with
\[
 d(u,q)=q^2/\|u\|^3,\qquad a_u=u\cdot T(q).
\]
At an integer parameter \(b\) use observations with
\[
             b^2<q\le2^{b^6},\qquad d(u,q)\ge b^{1400000}             \tag{1}
\]
and call them eligible. For sufficiently large \(b\) their
augmented vectors \((u,a_u)\) have joint rank at most two by
[Patch.rank](Dec30QCPatchRank.lean) with parameter \(b^2\).

Let \(W,V\) be independent eligible observations,
\(L=W\times V\), with \(F(L)\ne0\) and \(\|L\|\le2^b\).
The line \(W\cdot X=a_W,\ V\cdot X=a_V\) has no rational point
\(P/E\) satisfying
\[
           F(P)=nE^3,\quad L\cdot J(P)=0,\qquad
                0<|E|\le2^b,\quad \|P\|\le2^b.                      \tag{2}
\]
This is [Scope.no_touch](Dec30QCSurgeTangent.lean) at \(h=b\),
since \(100b\le b^2\) and \(b^{1400000}\le2^b\) eventually.

## A first small observation

Suppose the conclusion fails. Choose one violating observation
at each sufficiently large integer \(s\), called its test.
If a test \(u\) at \(q\) is perpendicular to an integral
\(L\ne0\), then for any nonzero entry \(u_i\),
\[
        p^{\nu_p(q)}\mid u_i L\cdot J(U),\qquad
        p^{\nu_p(q)}/\|u\|\ge q^{0.32}.                             \tag{3}
\]
This follows from the cross-product congruences at the indicated
prime power. A fixed plane cannot contain infinitely many tests,
by rational independence.

There are arbitrarily large integers \(a\) such that all tests
for \(a\le s\le a^2\) are parallel. Otherwise every such interval
eventually contains an independent pair. Use the enlarged intervals
\([a,2a^2]\) and \([a+1,2(a+1)^2]\), whose overlap contains
\([a+1,(a+1)^2]\). All tests in their union meet (1) at
\(b=3a^2\), so the independent pair in the overlap forces their
planes to coincide. Induction gives a fixed plane for all late tests,
contradicting (3).

Choose a primitive integer vector \(W\) on the common ray,
and let \(r\) be the largest power of \(p\) at which it is an
observation. This exists by rational independence. The gradient
has a unit coordinate at \(p\), so vanishing of the cross product
modulo a power of \(p\) suffices for the observation property.
Consequently every test parallel to \(W\) satisfies
\(r\ge p^{\nu_p(q)}/\|u\|\) by cancelling the integer content.
In particular \(r\ge2^{0.32a^2}\) by the last test and
\(\log\|W\|=O(a)\) by the first. With \(t=\log r\),
\[
                 \|W\|=r^{o(1)},\qquad |a_W|\le r^{o(1)}             \tag{4}
\]
as \(a\to\infty\). The charge estimate follows from
[charge_upper](Dec30QCBandUpper.lean) on \(\{p\}\), giving
\(|a_W|\ll\|W\|^3\).
All entries of \(W\) are eventually nonzero and pairwise distinct,
since each forbidden equality defines a fixed rational plane and the
same cancellation as in (3) at \(r\) applies.

## A projected sequence

Use \(b=\lceil4t^2\rceil\) in (1) for the rest of the proof.
Take \(V\) the test at \(s=\lceil 3.2t\rceil\).
It is independent of \(W\) since \(q^{0.32}>r\). We have
\[
          \|V\|\le r^{2.2},\quad |a_V|\le r^7,\quad
          L=W\times V,\quad D=\|L\|\le r^{9/4}
\]
for large \(t\), using the crude charge bound \(|a_V|\ll q^2\).
Moreover \(F(L)\ne0\) by Fermat's theorem for cubes, since two
entries of \(W\) would otherwise coincide. Both observations
are eligible. So is the test at \(s=\lceil t^2\rceil\),
hence it is perpendicular to \(L\). Equation (3) gives
\[
             p^J\mid L\cdot J(U),\qquad J\log p\ge0.32t^2.           \tag{5}
\]

Take \(j_0,j_1\) least with
\[
                   p^{j_0}\ge r^7,\qquad p^{j_1}\ge 2^{t^2/10}.
\]
For each \(j_0\le j\le j_1\) use the
[projection lemma](Dec30QCSurgeProjected.lean) to get an observation
\(u_j\) at \(p^j\) with
\[
          \|u_j\|\ll_p (D p^j)^{1/2},\qquad
              d(u_j,p^j)\gg_p (p^j/D^3)^{1/2}.                    \tag{6}
\]
Indeed for \(h=\lceil\log_p D\rceil\), \(3h\le j\) and
\(j+h\le J\), and the gradient has a unit entry.
The lower bound \(\gg r^{1/8}\) for the ratio gives eligibility.
All these observations are independent of \(W\), since
\(p^j/\|u_j\|>r\).

A change at \(j>j_0\) means that \(u_{j-1},u_j\) are independent.
At a change \(T(p^j)\) lies on the line of \(W,V\).
Indeed by [one-step comparison](Dec30QCBandStep.lean)
the charge of \(u_{j-1}\) is unchanged at \(T(p^j)\), and the
augmented rank bound applies. There are no changes at
\(p^j\ge r^{2000}\). To see this parametrize that line as
\((B+xL)/z\) with \(z\) a nonzero entry of \(L\), and \(x\)
the corresponding coordinate, using Cramer's rule.
Here \(\|B\|,\|L\|,|z|\le r^{30}\). The polynomial
\[
                         f(x)=F(B+xL)-nz^3
\]
and its derivative vanish modulo \(p^j\) at the corresponding
coordinate of \(T(p^j)\), by (5). Its discriminant, divisible
by \(p^j\) by translation, has size below \(r^{500}\), so vanishes.
For coefficients \(l,c,d,e\) in descending order, \(l\ne0\),
the repeated root is \((9le-cd)/(2(c^2-3ld))\), or \(-c/(3l)\)
if the denominator vanishes. Its height is below \(r^{250}\),
giving a point forbidden by (2).

## Recovering a point on the line

Let \(i\) be the start of the final run of parallel observations.
Then \(p^i\le r^{2001}\). Let \(N\) be primitive on this ray.
Cancellation of the content of \(u_{j_1}\) shows that \(N\)
is itself an observation at \(p^k\) with \(k=\lfloor j_1/3\rfloor\).
For \(i\le j\le k\), \(d(N,p^j)\ge d(u_i,p^i)\), so one-step
comparison gives \(N\cdot T(p^k)=N\cdot T(p^i)=z_0\).
Contraction with \(T(p^k)\) gives
\[
                        nN\equiv z_0 J(T(p^k))\pmod{p^k}.
\]
No entry of \(N\) vanishes, by the same plane argument as (3).
The logarithmic heights of \(n,N,z_0\) are \(O(t)\), whereas
\(k\log p\gg t^2\). Thus
[Guide.recover and Point.height](Dec30QCLocalPoint.lean)
give a reduced rational point with
\[
 \begin{gathered}
   F(P)=nE^3,\quad N\cdot P=E z_0,\quad J(P)\parallel N,\quad
    P\equiv EU\bmod p^i,\\
   E\ne0,\qquad
     \max(\|P\|,|E|)\ll_n\|N\|^{1/2}\ll_{n,p}(Dp^i)^{1/4}.
 \end{gathered}                                                       \tag{7}
\]
The retained precision \(i\) is possible since \(i\log p=O(t)\).
Rank on \(u_i\) gives \(L\cdot J(P)=0\).

Put \(\Delta=W\cdot P-Ea_W\). If \(i>j_0\), the change at \(i\)
and (7) give \(p^i\mid\Delta\), while
\[
               |\Delta|\le r^{o(1)}(D p^i)^{1/4}=o(p^i).
\]
If \(i=j_0\), use [successive transfer](Dec30QCBandStep.lean)
at \(W,r\) through the largest power \(p^\ell\)
at most \(c_p r^2/\|W\|^3\), with \(c_p>0\) sufficiently small.
Thus \(W\cdot T(rp^\ell)=a_W\). Since
\(rp^\ell=r^{3-o(1)}\le p^i\), (7) and compatibility give
\(rp^\ell\mid\Delta\). Now
\[
       |\Delta|\le r^{o(1)}(Dp^{j_0})^{1/4}
                              \le r^{37/16+o(1)}=o(rp^\ell).
\]
Both cases imply \(\Delta=0\). Thus \(P/E\) lies on the two
planes of \(W,u_i\), and hence on the line of \(W,V\) by rank.
Its height is bounded by \(2^{O(t)}<2^b\). This contradicts (2),
proving the theorem.

## Scope

The cited lemmas are Lean inputs. The argument in this note has
not been checked in Lean. It is conditional on a critical row
at every positive modulus.
