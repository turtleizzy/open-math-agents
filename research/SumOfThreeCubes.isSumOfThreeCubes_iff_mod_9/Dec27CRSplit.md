# Completely split cubic residuals and prescribed prime powers

Let \(n=3m\), where \(m>0,\ 3\nmid m\). Write
\(F_m(z)=m^2z^3-3\), so \((mz)^3-n=mF_m(z)\).
Call an integer split if every positive prime divisor is \(1\bmod 3\).
The following results are proved in Lean in the namespace
\(\texttt{ThreeCubesResearch.CRSplit}\).

* [split_unbounded and split_coordinate](Dec27CRSplitResidual.lean) give
  arbitrarily large integers \(z\equiv1\bmod3\), with \(mz\) even, such
  that \(F_m(z)>1\) is split and has no prime divisor up to any prescribed
  bound. The construction uses a quadratic polynomial on an arithmetic
  progression.
* [cofactor](Dec27CRSplitAllocation.lean) allows an arbitrary positive
  split multiplier \(d\) for which \(F_m\) has a root at every prime
  dividing \(d\). Fix \(J>0\) divisible by \(d\) with the same prime
  support, a unit \(u\bmod J\), and a bound \(M\). One can achieve
  \[
              F_m(z)=d A,\qquad A\equiv u\bmod J,\qquad
              p\mid A\ \Longrightarrow\ p>M,\quad p\equiv1\bmod3.
  \]
  Here and below \(p\) ranges over positive primes. Thus an arbitrary
  allocation to \(d\) can be made in advance, including repeated prime
  factors. For example \(J=d^s\), \(s\ge1\), works.
* [allocation](Dec27CRSplitAllocation.lean) and
  [prescribed](Dec27CRSplitDirection.lean) give independent choices at
  any finite set of marked split primes. At each such \(p\) choose a root
  of \(F_m\bmod p\), a root \(j\) of \(j^2+3\bmod p\), an order
  \(e\ge1\) and a unit \(u_p\bmod p\). The specialization has the chosen
  root class, with \(F_m(z)\equiv p^e u_p\bmod p^{e+1}\). One specified
  conjugate in the norm identity below carries the whole order \(e\).
  The other conjugate is a unit. One can also prescribe the residual
  itself to arbitrary additional finite precision. All unmarked primes
  up to \(M\) are excluded.

## An integral construction

Choose \(u>0\) divisible by \(m^2+24\) with
\(H=m^2+3mu-3\) a sufficiently large prime. The common divisor of
\(m^2-3\) and \(3m(m^2+24)\) is one, so this follows by Dirichlet's
theorem on primes in arithmetic progressions. Put
\[
                K=H+3u^2,\qquad B=m^2K^3-3H^3 .
\]
Then \(H,K,B\equiv1\bmod3\), \(mK\) is even, and \(H\) is coprime to
\(mK\). In particular \(B\) is odd and coprime to \(H\). The identity
\[
       4B=H^2(H+m^2-3)^2+3m^2u^2(H+2K)^2
\]
gives positivity. If an odd inert prime divides \(B\), both norm
coordinates must vanish modulo that prime. Since \(H,m\) are units and
\(u=0\) would give \(2H=0\), this implies
\(H=-2u^2,\ 3m=-4u,\ m^2-3=2u^2\). Hence \(m^2+24=0\), forcing \(u=0\)
after all. This proves that \(B\) splits.
See [SplitSeed](Dec27CRSplitSeed.lean).

More generally retain \(H,K,B>0\) satisfying the same congruences,
parity, coprimality, splitness and \(B=m^2K^3-3H^3\). Put
\[
           C=m^2K^4+24KH^3,\qquad D=4BH,\qquad Dz=C+3t^2.
\]
To solve the last equation in integers, choose \(j^2=-3\bmod BH\),
then take \(t=0\bmod4,\ t=jmK^2\bmod B,\ 3t=jmK^2\bmod H\).
The square root exists by [SplitPrime](Dec27CRSplitPrime.lean).
At \(B\) use \(C=9m^2K^4-8BK\). The resulting \(t\) is coprime
to \(BH\). Replacing \(t\) by \(t+Dr\) replaces \(z\) by
\[
                         z+6tr+3Dr^2
\]
and preserves \(2\mid mz\) and \(z=1\bmod3\).
See [SplitChart](Dec27CRSplitChart.lean).

For every specialization, with \(h=Hz-K\), one has
\[
           4BH^3 F_m(z)=(2B+3m^2K^2h)^2+3(mt h)^2.       \tag{1}
\]
An inert prime dividing \(F_m(z)\) must be odd and the two norm
coordinates vanish there. Since \(B,m\) are units, \(h\ne0\) and
\(t=0\) at that prime. It must divide the fixed integer
\(m^2 C^3-3D^3\), which is one modulo three.
This [restriction](Dec27CRSplitIdentity.lean) leaves only finitely
many primes to exclude. For \(p>3\) the quadratic in \(r\) is nonconstant
modulo \(p\). For \(p\ge7\) the residual polynomial has degree at most
six, so admits a nonroot. At five use injective cubing. At two and
three the residual is already a unit. See
[SplitLocal](Dec27CRSplitLocal.lean) and [SplitCRT](Dec27CRSplitCRT.lean).
The Chinese remainder theorem now supplies the asserted progression.

## Prescribing conjugates

Start a second progression with \(H=1\), taking \(K\) from the first
one. At each marked prime with prescribed root \(a\bmod p\) require
\[
             F_m(K)\ne0,\qquad W=K^2-2Ka-2a^2\ne0\bmod p.
\]
The product has degree at most ten in the initial parameter. For \(p=7\)
the second factor cannot vanish, since three is a nonsquare and \(a\)
is a unit. This proves [select_chart](Dec27CRSplitSelect.lean).
Now \(B=F_m(K)\), \(h=z-K\). Modulo \(p\),
\[
           Da-C=-m^2W^2,\qquad
           2B+3m^2K^2(a-K)=m^2(a-K)W .
\]
Given the chosen root \(j^2=-3\), take \(3t=jmW\). This forces
\[
       2B+3m^2K^2h+jmt h=0,\qquad
       2B+3m^2K^2h-jmt h\ne0 \pmod p.
\]
The [simple-root lifts](Dec27CRSplitLift.lean) first solve
\(F_m(z)=b\) with any \(b=0\bmod p\) to arbitrary prescribed finite
precision, then solve \(3t^2=Dz-C\) with the chosen sign.
Since \(D\) is a unit, \(t\) is freely attainable by moving \(r\).
Equation (1) transfers the exact order of \(F_m(z)\) to the chosen
conjugate for any compatible lift of \(j\) modulo \(p^{e+1}\).
See [SplitBranch](Dec27CRSplitBranch.lean) and
[SplitPower](Dec27CRSplitPower.lean).

## What is still required for three cubes

This construction retains the factor \(m\), including any inert primes
in it. Thus it applies even when \(n-(mz)^3\) fails the unit hypotheses
at those primes in [the earlier primitive construction](Dec26Primitive.md).
The [earlier norm approximation](Dec26LiftApplications.md) controls a
linear trace with a different choice of multiplier. Here, for a fixed
choice \(F_m(z)=d A\), the required pair of cubes with sum \(md\)
would follow from
\[
               4A=m^2d^2+3v^2,\qquad v\equiv md\bmod2,
\]
by taking the three integers \(mz,-(md+v)/2,-(md-v)/2\).
The results above give no exact equality of this form. The conjugate
choice in (1) concerns the displayed norm with extra factor \(4B\)
when \(H=1\). It does not prescribe the trace of a norm generator of
\(A\).
