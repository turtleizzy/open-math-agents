# Why one formula cannot recover integral pairs on these Pell orbits

Let \(n>0\) be a noncube integer and assume \(v_p(n)\le2\) for
every prime \(p>3\). This last condition is available in the
three-cube problem by removing cube factors prime to six.
Fix an integer \(c\) with \(|c|^3>n\) and
\(\Delta=3(4c^6-n^2)\) nonsquare. In the
[Pell construction](Dec29ICNPell.md), let \(u(t)\) be the
first integral coordinate at the parameters \(t=\lambda^j\).
Here \(\lambda>1\) is a real quadratic unit of norm one.

**Theorem on paper.** For every \(r\ge1\) and every integer
offset \(b\), there are no two fixed rational functions
\(x(T),y(T)\), even with complex coefficients, giving integers
and satisfying
\[
                x(T)^3+y(T)^3=n-u(\lambda^b T^r)^3
                \tag{1}
\]
at infinitely many \(T=\lambda^j\).

This rules out rational formulas in the basic unit parameter,
including those using both Pell coordinates. Separate integer
pairs for different terms remain possible, as do other choices
of the third coordinate. No lower bound on the size of any
individual solution follows.

We write \(K=\mathbf Q(d)\), \(d^2=\Delta\), \(\eta=\lambda^b\).
The function \(u\) is the Laurent polynomial of
[the unramified obstruction](Dec30IXTorus.md). If \(p>3\)
divides \(n\) and \(p\nmid c\), that result rules out (1)
identically for rational functions over \(K\). The rest of
this note treats the complementary case by a different argument
that uses integrality. The precise hypothesis for this argument
is that the reduced denominator of \(c^3/n\) be supported at
two and three.

## From integer values to a small factor

A function taking integer values at infinitely many \(T=\lambda^j\)
belongs to \(K(T)\). Indeed rational interpolation with sufficiently
many of those inputs and outputs determines the function over
\(K\). More explicitly, choose numerator and denominator degree
bounds from a given expression in lowest terms. The homogeneous
linear equations from more inputs than the sum of the two bounds
have a nonzero solution over \(K\), and the cross product with
the original expression vanishes identically. Thus (1) holds
as an identity. Writing a bar for conjugation of \(K\), we obtain
\[
                  x(T)=\bar x(1/T),\qquad y(T)=\bar y(1/T)
\]
by the same infinite set.

In fact these functions are Laurent polynomials. For
\(x=P/Q\) with coprime polynomials over \(K\), clear coefficients
and a Bézout relation over the integers of \(K\). Every nonzero
\(Q(\lambda^j)\) at the given terms then divides a fixed nonzero
integer. Its absolute norm is unbounded along either direction
of the index if \(\deg Q>\operatorname{ord}_0 Q\), by multiplying
the two leading asymptotics at \(\lambda^j,\lambda^{-j}\).
Thus \(Q\) is a monomial. The same holds for \(y\).

Write \(U=u(\eta T^r)\), \(S=x+y\). Since \(K\) is real, the
highest exponent of \(x^2-xy+y^2\) is \(2m\), where \(m\) is
the larger highest exponent of \(x,y\). The reciprocal symmetry
shows that each nonzero Laurent polynomial here has opposite
extreme exponents. From
\[
           S(x^2-xy+y^2)=n-U^3
\]
we get \(s+2m=3r\) with \(s\) the highest exponent of \(S\).
Since \(s\le m\), we have \(s\le r\).

If \(s=0\), \(S\) is a nonzero rational constant and
\(3S(x-y)^2=4(n-S^3/4-U^3)\). The map \(u(t)=a t+b_0+c_0/t\)
has only two critical values arising at nonzero finite \(t\).
At any noncritical finite value the substitution \(t=\eta T^r\)
preserves simple roots. If \(n-S^3/4\ne0\), at least one of
its three cube roots is such a value, contradicting a square.
If \(4n=S^3\), zero is noncritical since the discriminant of
the numerator of \(u\) vanishes only if \(c^6=4n^2\) in our
range. That equality would make \(|c|^3=S^3/2\), impossible
over the rationals. The zeros of \(U^3\) now have order three,
again impossible.

Consequently \(T^s S\) is a polynomial of positive degree
\(2s\le2r\) with nonzero constant term. Each of its roots must
be a zero of \(n-U^3\). We will prove that every such zero has
degree at least \(3r\) over \(K\).

## The six conjugates

Put
\[
      \tau=c^3/n,\qquad R=d/n,\qquad
      \gamma=\frac{2(3\tau+R)}{R+3},\qquad z=t/\gamma .
\]
Substitution gives
\[
     \frac{u(t)}c =
       \frac{(\tau^2-1)(z+z^{-1})+3\tau}{4\tau^2-1}.
\]
In particular \(R^2=3(4\tau^2-1)\) and
\[
      (3\tau-R)(3\tau+R)=3(1-\tau^2),\qquad
      (R-3)(R+3)=12(\tau^2-1).
      \tag{2}
\]

Suppose \(T_0\ne0\) is a zero of \(n-U^3\). Set
\(a=T_0^r\), \(z=\eta a/\gamma\), \(X=c/u(\eta a)\).
Then \(X^3=\tau\) and
\[
 \begin{aligned}
     Q&=X^4+X^2+1,\qquad (X^2-1)Q=\tau^2-1,\\
     z+z^{-1}&=\frac{Q+3X^4}{XQ},\\
     \bigl(XQ(z-z^{-1})\bigr)^2&=(X^2-1)^2(1-4\tau^2).
 \end{aligned}                                                   \tag{3}
\]
[Lean identities](Dec30IXRoot.lean)

The cubic for \(X\) stays irreducible over \(K\) because \(n\)
is a noncube and \(K\) has degree two. Since \(K(X)\) admits a
real embedding and \(1-4\tau^2=-R^2/3\), equation (3) shows
\[
       K(a)=K(X,\omega)=L,\qquad [L:K]=6,
\]
where \(\omega\) is a primitive cube root of unity.
In particular the six choices from the three \(X\)'s and
the two roots for \(z\) are conjugate over \(K\). Thus any
power condition on \(a\) in \(S_0=L(i)\), \(i^2=-1\), also
holds for all six. Here \(S_0/K\) is a splitting field.

## Degree from prime powers

We will show that in \(S_0\), \(a\) is neither a fourth power
nor a \(q\)-th power for any odd prime \(q\). This implies
\([S_0(T_0):S_0]\ge r/2\). Indeed over any field containing \(i\),
\(Y^m-v\) is irreducible if \(v\) is not a \(q\)-th power for
any prime \(q\mid m\). For a prime exponent this follows by
taking the product of the roots in any proper factor. For
\(m=qk\) use induction first at \(k\). If a root of \(Y^k-v\)
became a \(q\)-th power in the field it generates, taking norms
would make \((-1)^{k+1}v\) a \(q\)-th power. The sign is always
a \(q\)-th power. This proves the irreducibility test.
If \(a\) is a square and \(2\mid r\), apply it to the two
binomials \(Y^{r/2}\pm\sqrt a\), both irreducible by the stated
power exclusions. Therefore
\[
    [K(T_0):K]=6[L(T_0):L]\ge6[S_0(T_0):S_0]\ge3r.
\]
[Lean binomial argument](Dec30IXKummer.lean) and
[Lean degree contradiction](Dec30IXDegree.lean).

## Valuations of the roots

Write \(|\tau|=N/D\) in lowest terms with \(N>D>0\).
Assume henceforth that \(D\) has no prime factors other than
two or three. This holds if \(p\mid c\) at every \(p>3\)
dividing \(n\), under our normalization.

For each prime \(p\) work in a fixed embedding into
\(\overline{\mathbf Q}_p\), with \(v(p)=1\). Denote the
ramification index of \(S_0\) by \(e\). If all six conjugates
\(a=\eta^{-1}\gamma z\) are \(j\)-th powers in \(S_0\),
all their values \(e v(a)\) and all differences of these values
are divisible by \(j\). We apply this with \(j=4\) or \(j=q\)
an odd prime. The offset \(\eta\) is a unit everywhere.

**Primes dividing \(N\).** Write \(l=v(\tau)>0\).
Then \(v(\gamma)=0\). At \(p>3\) this follows from (2), and
at three the two quantities \(R+3,3\tau+R\) both have valuation
\(1/2\). At two, \(R^2=-3(1-4\tau^2)\), where \(1-4\tau^2\)
is a square, so \(R\) lies in an unramified extension.
Both \(R\pm3\) have valuation one by (2) and reduction
modulo two. Formula (3) now gives \(v(z)=\pm l/3\) at all
such primes.

Before adjoining \(X\), the field generated by \(R,\omega,i\)
has ramification index dividing two. Indeed away from two and
three it is unramified. At two only \(i\) can add ramification,
and at three \(1-4\tau^2\) is a square, so only the quadratic
extension from \(\omega\) is needed for ramification. Adjoining
\(X\) has degree dividing three since the field contains
\(\omega\). Hence \(e\mid6\), and \(j\mid2l\). Consequently
\(N\) is a \(q\)-th power in the odd case and a square in the
fourth-power case.

**Primes \(p\ne3\) dividing \(N^2-D^2\).** Set
\(l=v(\tau^2-1)>0\). The field \(L\) is unramified here.
For odd \(p\) this follows from \(R^2\equiv9\bmod p\),
and for \(p=2\) we have \(R^2\equiv1\bmod8\).
The cubic for \(X\) is separable on reduction.
Among the three choices of \(X\), one has \(X^2\equiv1\)
and \(Q\) a unit. The other two have \(X^2-1\) a unit, so
\(v(Q)=l\). By (3) there are therefore choices with \(v(z)=0\)
and with \(v(z)=l\). For \(p>3\) also \(S_0\) is unramified
and \(j\mid l\).

In fact \(N,D\) **cannot both be odd**. Otherwise at two the
preceding difference of valuations gives \(j\mid e l\) with
\(e\mid2\). Write \(j'=j/\gcd(j,2)>1\), so \(j'\mid l\).
The unit choice of \(z\) requires \(j'\mid v(\gamma)\).
But by (2) the pair \(3\tau\pm R\) has valuations
\(1,l-1\), and \(R\pm3\) has valuations \(1,l+1\), in some
order. In both pairs the smaller valuation is one since their
sum or difference is twice a unit. Hence
\[
                 v(\gamma)=1+v(3\tau+R)-v(R+3)
                    \equiv\pm1\bmod j',
\]
a contradiction.

**At three in the fourth-power case.** We claim
\(9\nmid N^2-D^2\). Otherwise \(l=v(\tau^2-1)\ge2\).
Now \(R^2=9(1+\frac43(\tau^2-1))\) is a square over
\(\mathbf Q_3\). Also \(\tau\equiv\pm1\bmod9\) has a cube root
\(X_0\in\mathbf Q_3\), by expanding \((\pm1+3u)^3\) and using
Hensel's lemma after division by nine. Thus \(e=2\).
The value \(Q(X_0)\) has valuation one, so (3) implies
\(v(z)=0\) there. For \(X=\omega X_0\) we have
\(v(X^2-1)=1/2\), as \(v(X_0^2-1)=l-1\). Thus
\(v(Q)=l-1/2>1\) and \(v(Q+3X^4)=1\).
The corresponding \(z\)'s have valuation
\(\pm(l-3/2)\). After multiplication by \(e\), the difference
from the first choice is odd, ruling out fourth powers.

## The last arithmetic step

In the odd-prime case \(N=A^q\). The numbers \(N+D,N-D\)
are odd and at least one is prime to three. All prime
exponents in that number are divisible by \(q\), so it equals
\(B^q\). This gives \(D=|A^q-B^q|\) with coprime positive
\(A,B\). But
\[
                 \Phi=A^{q-1}+A^{q-2}B+\cdots+B^{q-1}
\]
is a divisor greater than three. It is odd. If \(3\mid\Phi\),
reduction modulo three forces \(A\equiv B\not\equiv0\)
and \(q=3\). In that case \(\Phi=(A-B)^2+3AB\) is divisible
by three only once. Either way \(\Phi\) has a prime factor
greater than three, a contradiction.
[Lean difference argument](Dec30IXSmooth.lean) and
[Lean prime-exponent exclusion](Dec30IXOddPower.lean).

For fourth powers, \(N=A^2\) and \(N^2-D^2\) is odd. All
prime exponents outside three are divisible by four and the
exponent at three is zero or one. If \(A^4-D^2=3B^4\), then
\(B\) is odd, impossible modulo eight. If \(A^4-D^2=B^4\),
then \(A^2+B^2\) divides \(D^2\). This sum is prime to three
and not divisible by four, since either divisibility would
force the corresponding prime to divide both \(N,D\). As
\(D\) is supported at two and three, this would give
\(A^2+B^2\le2\), contrary to \(A>B\ge1\).
[Lean fourth-power exclusion](Dec30IXFourthPower.lean).

This completes the power exclusions and hence the proof.
The linked Lean files verify the displayed algebraic identities,
the binomial lower bound, the degree argument with its stated
field hypotheses and the final arithmetic exclusions. The
interpolation and Laurent reductions, local valuation and
ramification arguments, and their assembly remain on paper.
