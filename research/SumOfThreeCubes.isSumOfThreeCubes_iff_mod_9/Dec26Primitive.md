# Forcing the odd prime divisors of a cubic residual to split

Fix a noncube integer \(n\). Write \(\theta^3=n,\ \omega^2+\omega+1=0\), and use the cubic order \(\mathbb Z[\theta]\), the Eisenstein order \(E=\mathbb Z[\omega]\), and their tensor product. Conjugation fixes \(\theta\). Write \(Q(b)=b\bar b,\ [b,c]=b\bar c+\bar b c\), and \(\delta=b\wedge c\) in the basis \(1,\omega\).

**Theorem on paper.** Suppose a nonzero integer \(L\) has no prime divisors outside \(2,3\). Let \(S\) be a finite set of primes containing those dividing \(6n\). For \(p\in S\) prescribe \(u_p\in\mathbb Z_p\) and assume

1. \(n-u_p^3\) is a unit for every odd \(p\in S\) with \(p\equiv2\bmod3\).
2. There exists \(B_p\) with \(B_p\bar B_p=L(\theta-u_p)\). Require integral coefficients in the displayed bases for \(p>3\), and allow coefficients in \(\mathbb Q_p\) at two and three.

Then there are integers \(u\) arbitrarily close to these values simultaneously, with \(|u|\) unbounded, such that
\[
             p\mid n-u^3,\quad p\ \text{odd}\quad\Longrightarrow\quad
             p=3\ \text{or}\ p\equiv1\bmod3 .
\]
In fact the values \(u\) can be taken along a single polynomial in an integral variable for any prescribed finite precisions. One can exclude three as well by prescribing \(u_3\) with unit residual.

The [Lean avoidance theorem](Dec26PrimitiveAvoid.lean) starts at an integral solution with a restriction at the primes of its determinant. Below the construction of that solution from local data and the growth argument are on paper. The scale \(L\) is important at two. The simpler [integral lift](Dec26LiftStrong.md) treats a fixed scale one.

## Preparing an integral solution

Write \(B=X+b\theta+c\theta^2\). Its norm equation amounts to
\[
 Q(X)+n[b,c]=-Lu,\qquad
 [X,b]+nQ(c)=L,\qquad [X,c]+Q(b)=0.                         \tag{1}
\]
First perturb each local solution so that \(b\wedge c\ne0\), preserving (1) and the value \(u_p\). Indeed, write \(J=1+2\omega\). Multiplication by
\[
       \frac{1+vJ(r\theta+s\theta^2)}{1-vJ(r\theta+s\theta^2)}
\]
has relative norm one and is integral for \(v\in\mathbb Q_p\) sufficiently small and integral \(r,s\). The derivative of the determinant at zero is twice
\[
 r(2Q(b)-[X,c])+s([X,b]-2nQ(c)).
\]
This follows from \(Jb\wedge c=-[b,c]\) and \(b\wedge Jc=[b,c]\). When \(\delta=0\) and both coefficients vanish, (1) gives \(Q(b)=0,\ L=3nQ(c)\). Thus \(c\ne0\), and \(b\) is a scalar multiple of \(c\), forcing \(b=0\). The second equation of (1) would give \(nQ(c)=L\), a contradiction. All these arguments take place in characteristic zero. If necessary multiply every \(B_p\) by one common product of powers of two and three and \(L\) by its square to ensure integrality everywhere.

Choose a nonzero integer \(\Delta\) sufficiently close to the local determinants. Adjust one column by a scalar arbitrarily close to one to give each local matrix exact determinant \(\Delta\). Recompute \(X\) from the last two equations of (1), whose determinant is \(3\Delta\), then \(u\) from the first. By continuity these local entries remain integral and preserve any prescribed finite precisions for \(u\) if the initial approximation is sufficiently close.

At each new prime \(p\mid\Delta,\ p\notin S\), take local \(b=0,\ nQ(c)=L,\ X=0,\ u=0\). This norm of a unit exists since the Eisenstein algebra is split or unramified at \(p\). Change \(b\) to have \(b\wedge c=\Delta\) with both coefficients divisible by \(\Delta\) in \(\mathbb Z_p\), possible since at least one coefficient of \(c\) is a unit. Now solve for \(X\). Its two linear targets are zero and \(-Q(b)\), so \(X\) is divisible by \(\Delta\) and \(u\equiv0\bmod p\). Thus \(p\nmid n-u^3\).

There exists an integral matrix of determinant \(\Delta\) arbitrarily close to the local matrices at this enlarged finite set \(S'\). To see this, multiply locally on the right by \(\operatorname{diag}(1,1/\Delta)\). Express each determinant-one matrix as a product of elementary shears by elimination, using identity shears to have the same sequence of positions at all places. Approximate all parameters simultaneously by rationals with denominators supported on \(S'\), using CRT after clearing denominators. Multiply back by \(\operatorname{diag}(1,\Delta)\). The result has integral entries at \(S'\) by closeness and at every other prime by construction. The solution for \(X,u\) is integral too, by continuity on \(S'\) and the unit denominators \(3\Delta,L\) elsewhere. We have obtained an integral (1) with the required local control. Any odd inert prime dividing \(6n\Delta L\) misses \(n-u^3\).

## A finite list of possible bad primes

Keep \(b,\Delta\) fixed. Use the notation
\[
       A=Q(b),\qquad H=[b,c],\qquad C=Q(c),\qquad
       4AC-H^2=3\Delta^2 .
\]
Suppose an inert prime \(p\equiv2\bmod3\) divides \(n-u^3\). Reduce (1) modulo \(p\) and evaluate at \(\theta=u\). Then \(Q(X+ub+u^2c)=0\), so \(X=-ub-u^2c\) by anisotropy. Consequently
\[
 -2uA-u^2H+u^3 C=L,\qquad A=uH+2u^2C.
\]
Eliminating \(C\), then \(H\), gives
\[
 3u^2 H+3u A+2L=0,\qquad
             27A^2u^2-27\Delta^2u^4-4L^2=0.
\]
The second congruence implies that \(p\) divides the **fixed integer**
\[
    E_0=N_{\mathbb Q(\theta)/\mathbb Q}
                 (-4L^2-27\Delta^2 n\theta+27A^2\theta^2).
\]
Indeed the element has value zero under evaluation at \(u\) modulo \(p\). Also \(E_0\ne0\) since \(n\) is a noncube and \(L\ne0\). [Elimination](Dec26PrimitiveBad.lean) · [Nonvanishing](Dec26PrimitiveMove.lean)

For \(c'=c+t b\), the new middle entry of the Gram matrix is \(H+2tA\). If \(p\nmid6n\Delta\), then \(A\ne0\bmod p\) by anisotropy. Since cubing is bijective modulo \(p\), there is only one possible \(u\bmod p\) with \(u^3=n\). Thus at most one \(t\bmod p\) can be bad. [Lean separation argument](Dec26PrimitiveShear.lean)

## One integral progression

Choose \(m\ne0\) supported on \(S\) and large enough in valuation to preserve the required precisions. For any integer \(k\) put
\[
 T=6n\Delta Lm\left(1-(n-u^3)^{|E_0|!}+k E_0\right),\qquad
 t=3TL\Delta.
\]
Replace \(c\) by \(c+t b\) and correct \(X,u\) by (1). The corrections are integral and the new value \(u'\) agrees with \(u\) modulo \(T\), since \(3\Delta\) and then \(L\) are the only denominators. [Lean correction](Dec26PrimitiveMove.lean)

An odd inert prime divisor of \(n-(u')^3\) must divide \(E_0\). If it misses \(n-u^3\), then it divides \(T\) by Fermat's theorem, impossible. Otherwise it misses \(6n\Delta Lm\), so \(t\) is nonzero modulo that prime. This contradicts the separation just proved. The factorial is a convenient explicit choice in the [Lean theorem](Dec26PrimitiveAvoid.lean). CRT also suffices.

Finally \(X'\) and \(u'\) are rational polynomials in \(k\). The values \(|u'|\) grow without bound. Indeed \(Q(c+t b)\) has positive quadratic leading coefficient in \(t\), and \(4Q(X')Q(b)\ge [X',b]^2=(L-nQ(c+t b))^2\). In the first equation of (1), the other term \(n[b,c+t b]\) grows at most linearly.
