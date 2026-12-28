# Removing powers of three from integral lifts

Assume \(3\mid n,\ 9\nmid n\). For \(P=(x,y,z,d)\) write \(L_m(P)\) if the [homogeneous simultaneous norm equations](Dec28EBSecant.md) hold at \(mP\). This means that integral \(A,B\) exist with
\[
       AB\bar B=m(d\theta-z),\qquad NA=m(x+y),\quad NB=m(x+\omega y).
\]
[RamScale](Dec28EBRamScale.lean) defines this as `ThreeCubesResearch.FixedGrid.AtScale n m P`. Here \(m\) can be signed.

## Stabilization

For every \(m\) divisible by three, every \(P\), and every \(j\ge0\),
\[
                         L_{27^j m}(P)\iff L_m(P).
\]
In particular, one can divide a common power of \(27\) out of a point while keeping any of the scalars \(3,9,27\).

Multiplying both factors by three multiplies the scalar by 27. In the other direction, a lift at \(27m\) has both norms divisible by 81. This forces both factors to be divisible by three in the indicated power bases. Dividing both by three then gives exactly the original equations.

For the coefficientwise step write \(n=3k\) and \(\pi=1+2\omega\). We have \(\pi^2=-3\), and \(\pi\) divides \(a+b\omega\) exactly when \(3\mid a+b\), so \(\pi\) is prime and \(\pi\nmid k\). Suppose \(81\mid N(a+b\theta+c\theta^2)\) over the Eisenstein ring. The norm is
\[
          a^3-k\pi^2 b^3+k^2\pi^4 c^3-k\pi^4 abc .
\]
First \(\pi\mid a\), so write \(a=\pi u\). Dividing the norm by \(\pi^2\) leaves a value divisible by \(\pi^6\) of
\[
        M(u,b,c)=\pi u^3-k b^3+k^2\pi^2 c^3-k\pi^3 u b c .
\]
Whenever \(\pi^3\mid M\), reduction modulo \(\pi\) gives \(\pi\mid b\), then division by \(\pi\) and reduction give \(\pi\mid u\), then division by another \(\pi\) gives \(\pi\mid c\). Dividing all three by \(\pi\) divides \(M\) by \(\pi^3\), so apply this twice. Thus \(3\mid a,b,c\). For the first factor \(A\) with rational integer coefficients use the same proof and take real coordinates. The Lean files [RamPrime](Dec28EBRamPrime.lean), [RamPure](Dec28EBRamPure.lean) and [RamOrder](Dec28EBRamOrder.lean) check the prime, divisibility steps, and specialization.

## Consequences for the two integral operations

* Let \(m=3^r,\ r\ge1\) and let \(g=\gcd(x,y,z)=3^s,\ s\ge0\). When \(x+y\ne0\), every integral direction \(D\) with \(T(P,D)=0\) gives
\[
            L_m(P)\ \Longrightarrow\ L_m(F(D)P-3T(D,P)D).
\]
Indeed the content bound for the center \(mP\) costs a multiplier \(27(mg)^6=27^{1+2(r+s)}\), removed by stabilization. This covers primitive centers at the universal scalar 27.

* Suppose \(P,Q\) have nonzero pair sums and scales \(a,b\), respectively. The homogeneous chord \(T(Q,P)P-T(P,Q)Q\) lifts at scalar \(3(ab)^2\). Stabilization therefore sends equal input scales \(27,3,9\) to \(3,9,27\), respectively.

These statements are [RamTangent](Dec28EBRamTangent.lean) and [RamSecant](Dec28EBRamSecant.lean), checked with the standard three axioms. The stabilization keeps the scalar bounded under these operations even when the fourth coordinates grow. It provides no automatic descent of that fourth coordinate to one.
