# One signed multiplier for each third coordinate

Fix an integer \(n\) and an integer \(z\) with \(R=n-z^3\ne0\). In the Eisenstein integers \(E=\mathbf Z[\omega]\), \(\omega^2+\omega+1=0\), write
\[
  N(a+b\omega)=a^2-ab+b^2,\qquad \ell(a+b\omega)=a+b .
\]
The following equivalence holds with no restrictions on the primes of \(n\) or on common factors of a triple.

**Canonical coefficient.** There is a unique signed squarefree \(m\) supported on primes \(p\equiv2\bmod3\) such that \(R=mN(A)\) for some \(A\in E\). Every factorization \(R=sN(C)\) has \(s=mN(L)\) for some \(L\in E\). In particular \(m\) minimizes the absolute value of the multiplier and has the sign of \(R\).
[Existence, uniqueness and factor theorem](Dec26DivideCore.lean) · [Prime classification](Dec26DividePrimes.lean)

**Exact test.** For this \(m\), the existence of integers \(x,y\) with \(x^3+y^3=R\) is equivalent to the existence of \(A=u+v\omega\) and \(L=a+b\omega\ne0\) in \(E\) satisfying
\[
 \begin{aligned}
                 mN(A)&=R,\qquad N(L)\mid N(A),\\
       (a-2b)u+(a+b)v&=m\,N(L)^2 .                              \tag{1}
 \end{aligned}
\]
Under these conditions \(A/L=x+y\omega\) has integral coefficients and \(x+y=mN(L)\). There is no choice of square root and no parity test. If \(\gcd(a,b)=1\) and \(3\nmid a+b\), the divisibility in (1) is automatic. The reverse implication, constructing \(x,y\), works even for other choices of \(m\).
[Exact division](Dec26DivideExact.lean) · [Primitive case](Dec26DividePrimitive.lean) · [Pointwise and full conjecture equivalences](Dec26DivideTest.lean)

Thus the general conjecture is equivalent to finding **one \(z\)** passing (1) at every admissible noncube. At fixed \(z\), both \(N(A)=R/m\) and \(N(L)\le N(A)\) give finite searches. Existence of a passing \(z\) is still open.

## Why the multiplier is canonical

Choose a decomposition \(R=mN(A)\) of least \(|m|\), starting for example with \(A=1\). Then \(m\) has no norm divisor larger than one. Conversely this property suffices. Given
\[
                         s N(C)=m N(A)\ne0 ,
\]
cancel common factors of \(C,A\) using [Euclidean division](EisensteinResidual.lean). Repeat with the reduced \(C\) and the conjugate of the reduced \(A\). We have \(sN(d)=mN(b)\) with \(d\) coprime to both \(b,\bar b\). Consequently \(N(d)\) and \(N(b)\) are coprime in \(E\), and \(N(d)\mid m\) already over \(\mathbf Z\). Thus \(N(d)=1\) and \(s=mN(b)\). This proves the assertion for all \(s\) and gives uniqueness.

An integer with no norm divisor larger than one is squarefree since \(N(p)=p^2\). It is prime to three since \(N(1-\omega)=3\), and no prime \(p\equiv1\bmod3\) can divide it by the [Jacobi sum construction](Dec26Image63Minimum.lean). Conversely any inert prime dividing a norm divides both coefficients, so its square divides the norm. This proves the classification. Repeating the two-coefficient divisibility at each inert prime shows that the prime factors of \(m\) are precisely the inert primes with odd valuation in \(R\).

## Why the quotient is integral

Put \(d=N(L)>0\), \(X+Y\omega=A\bar L\). The last equation in (1) is \(X+Y=md^2\), while
\[
                   N(X+Y\omega)=dN(A)\equiv0\bmod d^2 .
\]
Reducing the norm with \(Y\equiv-X\bmod d^2\) gives \(d^2\mid3X^2\). This forces \(d\mid X\), including at 3. Therefore \(d\mid Y\) too. Now \(C=(X+Y\omega)/d\in E\) satisfies \(\ell(C)=md\), and
\[
               x^3+y^3=\ell(C)N(C)=mN(A)=R.
\]
Conversely take \(C=x+y\omega\), put \(s=x+y\), use \(s=mN(L)\) from the factor theorem and set \(A=CL\).

For the primitive case, \(d=(a-2b)(a+b)+3b^2\) is coprime to \(a-2b\). The identity
\[
                 (a-2b)Y=vd-b(X+Y)
\]
shows that \(d\mid X+Y\) alone suffices for both coordinates to be divisible by \(d\). Equivalently \(L\mid A\) precisely when \(d\mid\ell(A\bar L)\). This also gives the congruence version for every \(M>0\),
\[
   \ell(A\bar L)\equiv m d^2\bmod Md
   \quad\Longleftrightarrow\quad L\mid A,\qquad
                  \ell(A/L)\equiv m d\bmod M .
\]
