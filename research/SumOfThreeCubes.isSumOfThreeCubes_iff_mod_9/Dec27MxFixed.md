# What congruences can tell us at one fixed frame

For signed integers set
$$
 F=x^3+y^3+z^3,\qquad K=-(x+y)(x^2-xz+z^2).
$$
Write $C(n,k)$ for the condition that $F\equiv n$ and $K\equiv k$ have a **simultaneous** solution modulo every nonzero integer. The triple can depend on the modulus. In the notation of the [matrix construction](Dec27MxApprox.md), $K(x,y,z)=-\det P(M(x,y,z))$.

## Two results

**Exact lifting.** Suppose $k(n+3k)\ne0$. Then $C(n,k)$ is equivalent to the following statement. For each nonzero integer $m$, there is a triple $(X,Y,Z)$ and there are integral matrices $U$ with arbitrarily large $|t|$ such that
$$
 E(n,t,U),\quad -\det P(U)=k,\quad m^2\mid t,\qquad U\equiv M(X,Y,Z)\pmod m.
$$
Here $E$ fixes $\det U=n$ and $\operatorname{tr}U=\operatorname{tr}(U^2)=0$, and requires the three trace pairings with the basis matrices to be $(t,t,0)$. The determinant identities are exact for every matrix in the family. [Lean equivalence](Dec27MxReachable.lean)

**Strictness.** For each nonzero $n\not\equiv\pm4\bmod9$, there are arbitrarily large $|k|$ satisfying both conditions above, for which no integral $U$ with this frame satisfies $E(n,0,U)$. Equivalently, there is no integer triple with $(F,K)=(n,k)$ at those frames. [Lean theorem](Dec27MxStrict.lean) · [Orthogonal matrix criterion](Dec26GCMatrix.lean) · [Frame identity](Dec26GUConeCyclic.lean)

The earlier [large inert factor argument](Dec27MxBound.lean) excluded exactness on families where the frame could depend on the modulus. The quantifiers here fix the frame **before** choosing any modulus. The conjecture leaves $k$ free.

## Lifting the product equation

Put $a=n+3k$. For $M\ne0$ divisible by $3a^2$, begin with
$$
 QR\equiv Z^3+a\pmod{M^3}.
$$
Neither $Q$ nor $R$ needs to be invertible. Choose $q=cp\equiv Q\bmod M^3$ where $c=\gcd(M^3,Q)$ and $p$ is an arbitrarily large signed prime with $|p|\equiv2\bmod3$, coprime to $M$. This uses the progression after dividing by $c$, avoiding the remaining primes of $M$ first. Write $M=3a^2u$ and $qR-Z^3-a=M^3v$. With $\delta=M^2uZ^4v$,
$$
 3Z^2\delta-M^3v=3M^2uv(Z^3-a)(Z^3+a).
$$
Since $c\mid Z^3+a$ and $c\mid M^3$, this expression and $\delta^2$ are divisible by $cM$. Thus $(Z+\delta)^3+a\equiv qR\bmod cM$. [Correction](Dec27MxCorrect.lean)

Choose $z$ in this last class with $z^3\equiv-a\bmod p$, avoiding divisors of $a^2-q^3$ away from $M$. This gives
$$
 qr=z^3+a,\qquad (q,r,z)\equiv(Q,R,Z)\pmod M.
$$
The avoidance condition ensures that the remaining norm cofactor can be inverted against $z$. [Product theorem](Dec27MxStrong.lean)

Use $R=X+Y-Z$, $W=X(X+Y)$, $Q=R^2+3RZ-3W$. The identity $QR=Z^3+F+3K$ supplies the input. Enlarge $m$ to be positive and divisible by $3ka$ and the requested modulus, set $N=km$ and $M=3a^2(3kN)$, and solve the two initial congruences modulo $M^3$. After exact product lifting, two divisions give
$$
 3v=r^2+3rz-q,\qquad kh=v^2-v(z+r)z+((z+r)z)^2.
$$
These divisions retain $v\equiv W$, $h\equiv-(X+Y)$ modulo $N$. Since $K\equiv k\bmod km$, the part of $X+Y$ supported on $m$ divides $k$. We can now apply the matrix lift while preserving the requested entries. Conversely, reduction of the two determinants immediately gives $C(n,k)$. [Exact row](Dec27MxReady.lean) · [Matrix lift](Dec27MxRealize.lean)

## Choosing $k$ once for all the primes

Use the [plane cubic](Dec27MxHesse.lean)
$$
 T=w^3-ay^3-3bwy-c,\qquad
 a=n+3k,\quad b=n+2k,\quad c=n^2+3nk+3k^2,\quad ac-b^3=k^3 .
$$
For $d=w+y^2$, put $A=yd+k$, $B=wy+n+k$. Then $T=d^3-(A^2+AB+B^2)$. Recovery uses $dx=-A,\ dz=B$.

### Small and exceptional primes

Take $m=500!\,|n|$. The [entry lemma](Dec27MxInput.lean) gives a rational triple $(X,Y,Z)/D$ with $D$ coprime to $m$ and $k_0=K(X,Y,Z)\ne0$. On the scaled cubic at $(D^3n,k_0)$ this gives a point at which $d\ne0$ and some partial derivative is nonzero. Indeed vanishing of both derivatives on the curve would imply $c(ac-b^3)=0$, impossible over the rationals at this frame. [Gradient](Dec27MxGradient.lean)

Let $d_0$ be the part of $d$ supported on $m$, and $h$ the corresponding part of that derivative. It suffices to impose
$$
 D^3 k\equiv k_0\pmod{L},\qquad L=h^2 d_0 m .
$$
A shift by $h d_0 m$ times an unknown reduces the lifting step, after division by $L$, to a polynomial with unit linear coefficient and higher coefficients divisible by $d_0m$. Iterating the resulting congruence gives all powers. In recovering $x,z$, spend $d_0^2$ of precision in the norm identity and cancel the invertible part of $d$. Finally divide out $D$ modulo powers of $m$. [Lifting](Dec27MxPower.lean) · [Recovery](Dec27MxDecode.lean) · [All powers](Dec27MxLive.lean) · [Open image](Dec27MxOpen.lean)

### Primes $p>500$ away from $n$

When $p\mid k$, require $n$ to be a cube modulo $p$. The choice $y=0,\ w=z^2,\ z^3=n$ is then smooth with $d\ne0$.

Suppose $p\nmid k$ and $b\ne0$ in the field. Viewed as a cubic in $w$, the discriminant of $T$ is
$$
 -27\big(a^2 y^6+(2ac-4b^3)y^3+c^2\big).
$$
The inner quadratic in $y^3$ has discriminant $-16b^3 k^3\ne0$, and $a,c$ cannot vanish together. Hence there is a simple nonzero root over the algebraic closure. If $b=0$, both $a$ and $c$ are nonzero. Put $w=u+vy$ with $v\ne0$ and $v^3\ne a$. Now the cubic in $y$ has discriminant
$$
 -27\big(a^2u^6-2ac(a+v^3)u^3+c^2(a-v^3)^2\big)
$$
with inner discriminant $16a^3c^2v^3\ne0$. In either projection at most six parameters come from $w=-y^2$, as substitution gives a polynomial with leading term $-y^6$. [First projection](Dec27QuadRegular.lean) · [Second projection](Dec27QuadOrdinary.lean)

For a polynomial $f$ of degree at most six with a simple geometric root $\alpha$, let $S$ consist of the inputs in the prime field where $f$ is a nonzero square. A Stepanov polynomial uses the 3,200 terms
$$
 (X-\alpha)^i ((X-\alpha)^p)^j f^{(p-1)e/2},
 \qquad i<200,\quad j<8,\quad e<2
$$
with nonnegative indices. Their distinct orders at $\alpha$ ensure linear independence. On $S$, Frobenius replaces $(X-\alpha)^p$ by $X-\alpha^p$. This works even if $\alpha$ is outside the prime field. For the first eleven iterates starting with order zero of $f\,d/dX$, imposing zero on the resulting low-degree polynomials costs at most $11(200+8+66)=3014$ homogeneous linear constraints. A nonzero solution vanishes to order at least eleven on $S$, giving
$$
 11|S|\le 200+10p .
$$
For $p>500$ there is therefore a nonsquare value after excluding the six bad inputs and the at most six roots. A cubic with nonsquare discriminant has a simple root in the prime field, since Frobenius cannot act by a three-cycle. This gives the desired point. [Weights](Dec27QuadWeights.lean) · [Differentiation](Dec27QuadOperator.lean) · [Linear conditions](Dec27QuadAux.lean) · [Bound](Dec27QuadBound.lean) · [Simple root](Dec27QuadSextic.lean) · [Selection](Dec27QuadSelect.lean) · [Frobenius](Dec27QuadCubic.lean) · [Prime powers](Dec27MxGoodPrime.lean)

### Assembling the frame

Write $k_0=b_0v$ with $b_0$ supported on $m$ and $(v,m)=1$. There is a unit class $u\bmod L$ with $D^3u\equiv v\bmod L$. For $q\equiv u\bmod L$ require only that $n$ be a cube modulo each prime of $q$ outside $m$. The preceding results and CRT give $C(n,b_0q)$. [Patching](Dec27MxJoin.lean) · [General sufficient condition](Dec27MxSupply.lean)

Taking $q$ to be a signed inert prime satisfies the cube condition. But an integral triple with this frame would imply $|q|^3\le 8|n|$ or $3q^2\le16|b_0|$. Choosing $|q|$ sufficiently large proves strictness.
