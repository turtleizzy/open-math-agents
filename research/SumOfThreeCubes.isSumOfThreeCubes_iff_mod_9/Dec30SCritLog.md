# Simultaneous windows with logarithmic losses

This is a paper argument using the rank, projection and tangent
lemmas of [Patch](Dec30QCPatch.md) and [Surge](Dec30QCSurge.md).
All logarithms are base two. Write \(F(X)=\sum X_i^3\),
\(J(X)=(X_i^2)_i\), with maximum norms.

Suppose \(n\) has no representation by three signed integer cubes
and there is a compatible row \(T\) with
\[
 F(T(q))\equiv n\pmod{q^2},\qquad
 d\mid q\ \Rightarrow\ T(q)\equiv T(d)\pmod d,\qquad
 \|T(q)\|\ll q^{4/3}.
\]
Let \(S\) be any fixed finite nonempty set of active primes, meaning
that \(U_p=\lim_j T(p^j)\in\mathbb Z_p^3\) is irrational for each
\(p\in S\). The [local theorem](Dec30QCLocal.md) says that all but
at most two odd primes are active and that \(J(U_p)\) has rationally
independent entries at each active prime.

**Theorem.** Fix any real \(A\ge1\) and put \(K=10^{16}+10A\).
There are arbitrarily large integers \(s\) such that for **every**
\(q\) supported on \(S\) in the window
\[
                   2^s\le q\le 2^s s^A
\]
one has
\[
     0\ne v\in\mathbb Z^3,\quad v\equiv xJ(T(q))\pmod q
             \quad\Longrightarrow\quad q^2<s^K\|v\|^3 .
\]
This complements [Swell](Dec30QCSwell.md) by reducing the loss
to a power of the logarithm on shorter intervals. The power is very
large. The result is conditional on a single compatible row of
critical growth.

The proof uses two different pairs of observations. A weak second
observation near the last modulus of a first ray gives a much
stronger second observation at a moderately larger scale. Now the
pair stays in the rank bound even when its parameter grows
exponentially. A projected sequence then supplies a ray whose height
is only a power of the logarithm of its own last modulus. This allows
a final transition at logarithmic loss.

## Inputs and notation

An observation is \(0\ne v\equiv xJ(T(q))\bmod q\), with
charge \(a_v=v\cdot T(q)\) and ratio \(d(v,q)=q^2/\|v\|^3\).
At parameter \(b\) call the observation eligible if
\[
          b^2<q\le2^{b^6},\qquad d(v,q)\ge b^{1400000}.
\]
The following facts apply for all sufficiently large integers \(b\).

1. All eligible augmented vectors \((v,a_v)\) together have rank
   at most two by [Patch.rank](Dec30QCPatchRank.lean) with parameter
   \(b^2\). More precisely all three-normal determinants and Cramer
   numerators vanish. Thus if \(W,V\) are independent eligible normals,
   every eligible affine plane contains the line
   \(W\cdot X=a_W,\ V\cdot X=a_V\).
2. For such a pair let \(L=W\times V\), with \(F(L)\ne0\) and
   \(\|L\|\le2^b\). The line has no point \(P/E\) with \(E\ne0\),
   \(F(P)=nE^3,\ L\cdot J(P)=0\) and
   \(\max(\|P\|,|E|)\le2^b\). This is
   [Scope.no_touch](Dec30QCSurgeTangent.lean) at \(h=b\).
   Indeed \(100b\le b^2,\ b^{1400000}\le 2^b\) eventually.
3. On the fixed support, \(|a_v|\ll\|v\|^3\) by
   [charge_upper](Dec30QCBandUpper.lean). For \(p\in S\) and
   \(p^j\le c_S d(v,q)\) one has
   \[
         v\cdot T(qp^j)=a_v,\qquad v\cdot U_p\equiv a_v\bmod p^j
   \]
   for a fixed \(c_S>0\), by [successive steps](Dec30QCBandStep.lean).
   In particular any eligible observation at \(p^j\) has the same
   pairing with \(T(p^{j+1})\).
4. For a primitive vector \(N\), let \(r(N)\) be the largest
   supported modulus admitting the observation \(nN\). It exists by
   [last](Dec30QCRimLast.lean). Every supported observation \(v\)
   parallel to \(N\) satisfies \(q\le r(N)\|v\|\) by content
   cancellation. Also, for each fixed nonzero integral \(B\),
   \(B\cdot v=0\) implies \(q\ll_B\|v\|\) by
   [plane_cap](Dec30QCBandPlane.lean). In particular if
   \(\|nN\|=r(N)^{o(1)}\) along a sequence tending to infinity,
   all entries of \(N\) are nonzero and pairwise distinct eventually.
   For any independent \(V\) we then have \(F(nN\times V)\ne0\).
   Otherwise Fermat's theorem for cubes would make two entries of
   \(N\) equal.
5. There are arbitrarily large integers \(a\) for which all eligible
   observations at parameter \(a\) on the fixed support and with
   \(q\le2^{a^5}\) are parallel by
   [sparse](Dec30QCBandSparse.lean).

Constants implicit below can depend on the row, \(n,S,A\).
Write \(m=|S|\).

## Projecting an observation into a sequence

Suppose \(W,V\) are independent eligible normals at parameter \(b\)
and \(L=W\times V\). If another eligible normal \(u\) occurs at a
supported \(q\ge 2^s\), then for some \(p\in S\)
\[
                      p^J\mid L\cdot J(U_p),\qquad
                        J\log p\ge s/(3m).                    \tag{1}
\]
Indeed \(L\cdot u=0\) by rank. For a nonzero entry \(u_i\),
\(q\mid u_i L\cdot J(T(q))\). Divide by \(\gcd(q,u_i)\) and use
\(q/\|u\|\ge q^{1/3}\), then take a largest prime power in the
remaining divisor.

Put \(D=\|L\|\), \(h=\lceil\log_p D\rceil\).
For every \(j\ge3h,\ j+h\le J\), the
[sharp projection lemma](Dec30QCSurgeProjected.lean) supplies an
observation \(u_j\) at \(p^j\) such that
\[
   \|u_j\|\ll_S |n|\sqrt{D p^j},\qquad
                 d(u_j,p^j)\gg_{n,S} (p^j/D^3)^{1/2}.         \tag{2}
\]
Multiply the vector from that lemma by \(n\) to pass from the
cross-product condition to scalar multiples of the gradient, using
\(F(T(p^j))\equiv n\pmod{p^j}\).

Here is a useful constraint on changes of direction. Suppose
\(F(L)\ne0\) and all coefficients of the two affine equations,
including their charges and \(n\), have absolute value at most
\(2^M\), with \(M\ge10,\ b\ge100M\). Two consecutive eligible
observations \(u_{j-1},u_j\) in (2) **must be parallel** whenever
\(p^j\ge2^{100M}\). Otherwise both charges hold at \(T(p^j)\)
by the one-step property. The rank bound puts \(T(p^j)\) on both
original planes. Choose \(i\) with \(z=L_i\ne0\). By Cramer's rule
the line has parametrization \((C+xL)/z\) with \(C_i=0\) and
\(\|C\|,|z|,\|L\|\le 2^{2M+1}\). At \(x=T(p^j)_i\), both
\[
                  f(x)=F(C+xL)-nz^3,\qquad f'(x)
\]
vanish modulo \(p^j\), using (1). The degree is three, the
coefficients have absolute value at most \(2^{8M}\) and the
discriminant is of size at most \(2^{36M}\). It is divisible by
\(p^j\), by translating the polynomial to that argument and using
the cubic discriminant formula. Thus it vanishes. For coefficients
\(l,c,d,e\) in descending order the multiple root is
\((9le-cd)/(2(c^2-3ld))\) or \(-c/(3l)\) if the denominator
vanishes. This gives a rational point of the line of numerator and
denominator at most \(2^{25M}\), satisfying the two equations
forbidden by input 2. This proves the constraint.

## Obtaining a small ray by increasing the rank parameter

Suppose towards contradiction that every sufficiently late window
at \(s\) has some supported observation with \(d\ge s^K\). Call
this a test at \(s\).

Take the integers \(a\) of input 5, with tests at \(a^2,a^4\).
They are in that strip for large \(a\). Take \(N\) primitive on
their common line. The first test gives \(\log\|nN\|=O(a^2)\)
and the second gives \(r=r(N)\ge2^{a^4/3}\). Thus with
\(t=\lfloor\log r\rfloor\), \(W=nN\) at \(r\) has
\(\|W\|=2^{o(t)}\) and \(d(W,r)\ge2^t\).

First use \(b=t^2\). The test \(V\) at \(4t\) is independent of
\(W\) since its modulus \(q>r^3\) gives \(q>r\|V\|\).
Both are eligible, with \(\|V\|\le2^{5t}\),
\(D=\|W\times V\|\le2^{6t}\). Apply (1) with the test at \(t^2\).
Take \(j\) least with \(p^j\ge2^{100t}\). The bounds of (2)
hold since \(J\log p\ge t^2/(3m)\). Thus \(U=u_j\) satisfies
\[
            \|U\|\le2^{54t},\qquad d(U,p^j)\ge2^{38t}.
\]
In particular \(U\) is independent of \(W\) by input 4.

Now increase the parameter to \(b=\lfloor2^{t/10^7}\rfloor\).
**Both \(W,U\) are still eligible.** Indeed \(b^2<r\) and
\(b^{1400000}\le2^{0.14t}\). All their affine coefficients
are bounded by \(2^{200t}\). Put \(L=W\times U\), so
\(D=\|L\|\le2^{56t}\) and \(F(L)\ne0\) by input 4.
Use the test at \(b\) in (1), possibly at a different prime.
Take \(j_0,j_1\) least such that respectively
\[
                 p^{j_0}\ge2^{30000t},\qquad
                 p^{j_1}\ge2^{b/(10m)} .
\]
Every \(j_0\le j\le j_1\) satisfies (2) and its observation is
eligible. In fact \(j_1+h\le J\) by (1) for large \(t\),
and \(d(u_j,p^j)\gg(2^{30000t-168t})^{1/2}\).
By the constraint on changes with \(M=200t\), all \(u_j\)
are parallel.

For a primitive \(N'\) on this line the first and last indices give
\[
             \|nN'\|\le2^{16001t},\qquad
                   \log r(N')\ge b/(30m).
\]
The second bound uses \(p^{j_1}\le r(N')\|u_{j_1}\|\).
In particular we now have arbitrarily large last moduli, denoted
again by \(r\), with \(t=\lfloor\log r\rfloor\) and
\[
               W=nN',\qquad \|W\|\le t^{K_0},\qquad K_0=10^{12}.
                                                                  \tag{3}
\]
The exponent works because \(m\) is fixed and
\(16001\cdot10^7<10^{12}\).

## The transition at a logarithmic loss

Use (3) with \(b=t^2\). The test \(V\) at \(s=3t+4\) is independent
of \(W\), again by \(q>r^3\). Both are eligible. Since
\(q\le r^3t^{A+2}\) eventually,
\[
 \|V\|\le r^2t^{(2A+4-K)/3},\qquad
               D=\|W\times V\|\le r^2t^{-10^{15}} .           \tag{4}
\]
Again \(F(L)\ne0\), where \(L=W\times V\). All affine
coefficients have size at most \(2^{20t}\) by input 3.

Use the test at \(t^2\) in (1). Take \(j_0,j_1\) least such that
\[
           p^{j_0}\ge\max(r^3,D^3t^{10^8}),\qquad
                      p^{j_1}\ge2^{t^2/(10m)} .
\]
All projected observations in (2) from \(j_0\) to \(j_1\)
are eligible since \(d(u_j,p^j)\gg t^{5\cdot10^7}\). All are
independent of \(W\), since \(p^j\ge r^3\) and
\(\|u_j\|<(p^j)^{2/3}\). Let \(i\) start the last consecutive run
of parallel directions through \(j_1\). Then \(p^i\le2^{O(t)}\)
by the constraint on changes with \(M=20t\) and by the upper
bound for \(p^{j_0}\). If \(i>j_0\), both affine equations hold
at \(T(p^i)\), by one-step comparison and rank at the change.

Let \(N_*\) be primitive on this terminal ray. It satisfies
\[
       \|N_*\|\ll (D p^i)^{1/2},\qquad
          N_*\times J(U_p)\equiv0\pmod {p^{\lfloor j_1/3\rfloor}} .
\]
For the second assertion cancel the content of \(u_{j_1}\), of
absolute value at most \((p^{j_1})^{2/3}\).
Write \(a=N_*\cdot T(p^i)\). There is a rational point \(P/E\)
such that
\[
 \begin{gathered}
 F(P)=nE^3,\quad N_*\cdot P=Ea,\quad J(P)\parallel N_*,
                  \quad P\equiv E U_p\pmod{p^i},\\
              0<\max(\|P\|,|E|)\ll(Dp^i)^{1/4},\qquad E\ne0 .
                                                               \tag{5}
 \end{gathered}
\]
Here are the details of recovery. Put \(k=\lfloor j_1/3\rfloor\).
For \(i\le j\le k\), \(nN_*\) is an observation at \(p^j\).
Its ratio is at least \(d(u_i,p^i)/|n|^3\), so the one-step
comparison gives \(N_*\cdot T(p^k)=a\). Contracting the tracking
congruence with \(T(p^k)\) gives
\(nN_*\equiv aJ(T(p^k))\bmod p^k\). The coefficients \(n,N_*,a\)
have size \(2^{O(t)}\), whereas \(k\log p\gg_S t^2\).
No coordinate of \(N_*\) vanishes for large \(t\) by input 4
at \(p^k\). Apply
[Guide.recover and Point.height](Dec30QCLocalPoint.lean)
to obtain (5), retaining precision at least \(i\). In particular
the reduced numerator satisfies \(J(P)=cN_*\) with \(c\mid n\),
and the level controls the denominator. Also \(L\cdot J(P)=0\)
by rank applied to \(u_i\).

It remains to put this point on the first plane. If \(i>j_0\),
then \(p^i\mid W\cdot P-Ea_W\) by (5) and the change at \(i\).
The absolute value is at most
\[
               O\big(t^{5K_0}(Dp^i)^{1/4}\big)=o(p^i)
\]
by (3), input 3, (4) and \(p^i\ge r^3\). If \(i=j_0\), use
input 3 at \(W,r\) through the largest \(p^\ell\) at most
\(c_S r^2/t^{3K_0}\). This is \(\gg_S r^2/t^{3K_0}\), with
\(\ell\le i\), and divides \(W\cdot P-Ea_W\) by (5).
Now
\[
         (Dp^{j_0})^{1/4}\ll_S
               r^{5/4}+D t^{10^8/4}\ll r^2 t^{-10^{14}}
\]
by (4). Thus also in this case the absolute value is strictly
smaller than the divisor. Consequently \(W\cdot P=Ea_W\).

Since \(W,u_i\) are independent, rank puts \(P/E\) on the
plane of \(V\) as well. Its height and \(\|L\|\) are bounded by
\(2^{O(t)}<2^b\). Together with \(L\cdot J(P)=0\) this contradicts
input 2, proving the theorem.

## Scope

The logarithmic amplification and final transition above are paper
arguments, not checked in Lean. The citations identify already
formalized inputs. The theorem gives no bounded loss or positive
density, and supplies neither the row nor an integral solution.
