# A geometric progression of target pair sums

**[Theorem in Lean](Dec26TriSigned.lean), ThreeCubesResearch.TriLift.progressions_iff.**
For any signed integer \(n\), the following two assertions are equivalent.

* \(n\not\equiv4,5\bmod9\).
* There are an integer \(p>1\) and a sign \(s\) such that for **all** \(j,k\ge0\), putting \(P=sp^j\), one can find integers \(x,y,z\) with
  \[
      z^3+P(x^2-xy+y^2)=n,\qquad 3^k\mid x+y-P.                  \tag{1}
  \]
  For \(n\ne0\) the base \(p\) is coprime to \(24n\).

Here \(p\) can be composite. The powers include \(j=0\). The sign and base are fixed before either exponent is given. There is no assertion that the same point works for all \(k\).

Indeed the difference from the requested level is exactly
\[
               x^3+y^3+z^3-n=(x+y-P)(x^2-xy+y^2).
\]
The converse implication in the theorem follows at once with \(k=2\) and the elementary obstruction modulo nine. To reach a solution of the three-cubes conjecture by (1) one still needs a way to obtain zero difference. There is no height bound in (1) that forces this. In particular it has not been shown that restricting the actual pair sum to one of the progressions suffices.

The proof here is elementary and formalized. The earlier [written result at arbitrary moduli](Dec26LiftApplications.md) uses an external prime theorem to produce an infinite set of distinct prime multipliers and also estimates the real sizes. Here we allow repeated prime factors and can start with *any* factor satisfying a finite arithmetic test.

## The factor test

Write \(E=\mathbb Z[\omega]\), \(\omega^2+\omega+1=0\), \(Q(a+b\omega)=a^2-ab+b^2\), and \(\ell(a+b\omega)=a+b\). Choose the sign so the level considered below has residue \(0,2,6,8\bmod9\), and assume \(n\ne0\). Change all three coordinates and the pair sum back by the same sign at the end. The zero level uses \(x=P,y=0,z=-P\).

Suppose \(C\in E\), \(p=Q(C)\), satisfy
\[
 (C,\bar C)=1,\qquad (p,24n)=1,\qquad w^3\equiv n\bmod p          \tag{2}
\]
for some integer \(w\). The [rotation theorem](Dec26TriRotate.lean) proves (1) for \(P=p\) and every \(k\). This includes \(C=1\). Conditions (2) persist under every power \(C^j\). To lift the cube root, the derivative \(3w^2\) is a unit modulo \(p\), even for composite \(p\). At each step add a multiple of \(p^i\) to correct the next digit. See [power stability](Dec26TriPowers.lean).

### Supplying nontrivial factors

There are two elementary constructions.

* On the rows \(0,2\bmod9\), put \(t=6n,\ y=n+1\) and take the primitive part \(C=a+b\omega\) of
  \[
          (t+y\omega)^3-n=g(a+b\omega).
  \]
  The imaginary coefficient \(3ty(t-y)\) is nonzero. The real coefficient is \(1\bmod6\) and \(1\bmod n\), while the imaginary coefficient vanishes modulo both. Hence \(6\mid b\) and \(p=Q(C)\ge3b^2/4>1\). Primitivity and the condition at three imply \((C,\bar C)=1\). Since \(b\) is invertible modulo \(p\), take \(w\equiv t-ya/b\bmod p\). The identity
  \[
   (tb-ya)^3-nb^3=Q(C)(3ty^2 b-y^3(a+b))
  \]
  proves the root condition. [Lean construction](Dec26TriPlain.lean)

* For the rows \(6,8\bmod9\) we use a construction that gives additional control of the multiplier. The [choice theorem](Dec26TriChoice.lean) gives \(C=a+b\omega\) satisfying (2) with
  \[
           a\equiv b\bmod3,\qquad d\mid b
  \]
  for **any** prescribed \(d\) prime to three. For \(d=2\), \(b\) is nonzero by the unit norm modulo three, so \(p>1\). The same construction of controlled factors works for \(n\equiv3\bmod9\) before the sign change. Its details follow below.

The first construction also works on \(6\bmod9\) and on \(8\bmod9\) except at \(-1\). The second gives a different orientation at three, needed to make a rotation that is trivial at other prescribed primes.

### Factors with controlled residues

For \(n\equiv3,6,8\bmod9\), prescribe any nonzero \(m\) prime to three. There are integers \(X,Y,Z,D\) satisfying
\[
 X^3+Y^3+Z^3=nD^3,\qquad (D,3Z)=1,\qquad
 m\mid D,\quad m\mid Y,\quad m\mid X+Z,\quad (m,X)=1,
 \qquad X\equiv Y\ne0\bmod3 .
\]
To prove this use the [five integral polynomial families](SeedCoefficients.lean) from the rational denominator construction. They have one endpoint at the flex \((1,-1,0,0)\) up to scale, in the order \(Z,X,Y,D\). The families can be chosen to have a second endpoint with \(D\) a unit at three after removing a scalar. For \(3,6\bmod9\), the numerator condition at three is automatic. For \(8\bmod9\) choose \(s=-4,-7,-1\) for \(n\equiv8,17,26\bmod27\) respectively. Then \(ns^3\equiv1\bmod27\). In the first family divide the second endpoint by \(2187\) to get \(X\equiv Y\equiv-1\bmod3\). [Unit endpoint](Dec26TwistUnit.lean)

The important point is to keep \(Z,D\) coprime globally after interpolation. In each of the five base families the first and fourth polynomials have no common zero. [The finite grid proof](Dec26TwistGrid.lean) tests 18 integers with spacing \(746914928760\), with respective offsets \(3,4,23,8,41\). The gcd of the two values is always between 1 and 64. A common integral polynomial divisor would take values bounded in absolute value by 64 and congruent modulo the spacing. It must be constant, since its degree is at most 17. By Gauss's lemma the rational polynomials are coprime. A resultant thus bounds the primes that can divide both values, adding only the primes of the first numerator at the flex for the extra factor of the parameter in the lifted denominator.

Include all those primes other than three with \(m\) at the flex endpoint. At three use the second endpoint. To account for the raw scales \(e=3^i u\) at the flex and \(a=3^j v\) at the other endpoint, divide the interpolation by \(u3^j\), increasing the CRT precision accordingly at both ends. A putative common prime of \(Z,D\) other than three would divide the normalized first coordinate at the flex, a unit at that prime. Three does not divide \(D\). [Exact interpolation](Dec26TwistSplice.lean)

Now enlarge \(m\) to include the part of \(24n\) prime to three. Divide \(X,Y\) by their gcd to get \(a,b\). The norm is coprime to \(3m\) and divides \(nD^3-Z^3\). The latter integer is coprime to \(D\), so \(Z/D\bmod Q(C)\) gives the root. [Primitive normalization](Dec26TwistSeed.lean)

In particular \(\bar C/C\equiv1\bmod m\) and \(\bar C/C\equiv\omega^2\bmod3\). This supplies the norm-one twist in the \(P=1\) part of the earlier written argument without the prime theorem. At any prime of \(Q(C)\) the two conjugate factors are coprime, the prime splits and \(n\) has a unit cube root. The earlier construction at the twist prime still works, with opposite valuations of the same positive magnitude in place of \(1,-1\).

The irrationality argument in the real estimate also extends to this twist. At least one prime exponent of \(C\) is prime to three. Otherwise unique factorization gives \(C=\varepsilon H^3\) with \(\varepsilon\) a unit. Modulo two the cube is 1 since \(E/2E\) has four elements. Since the chosen \(C\) is a scalar unit modulo two, \(\varepsilon\) must be a sign. That would make \(C\) a scalar modulo three, contrary to the required nonzero equal coefficients. At such a prime the difference of split valuations of \(\bar C/C\) is nonzero modulo three.

## Solving the trace condition at three

Use the cubic algebra \(\theta^3=n\) and the norm \(N\) of the [effective lifting theorem](Dec26LiftStrong.md). We seek \(B\) with
\[
 B\bar B=\theta-z,\qquad N B=C b,\qquad A=x+\omega y=T b
\]
where \(T\) is an Eisenstein unit. These identities force the exact equation of (1). Put \(L=\ell(T\bar C)\). If \(N B\equiv S\bmod 3^k E\) for an integer \(S\) and \(LS\equiv p^2\bmod3^k\), then
\[
        p\ell(A)=\ell(T\bar C\,N B)\equiv p^2\bmod3^k,
\]
as required. [Projection](Dec26TriProject.lean)

To find \(T\), write \(C=a+b_0\omega\). The six options for \(L\) are \(\pm(a-2b_0),\ \pm(a+b_0),\ \pm(b_0-2a)\). [A finite check](Dec26TriRotate.lean) modulo nine proves the following choices are always possible.

| \(n\bmod9\) | \(L\bmod9\) | Initial \(v\) |
|---|---|---|
| 0 | \(p^2\) | \(-1\) |
| 2 | \(p^2\) | \(1\) |
| 6 | \(7p^2\) | \(-1\) |
| 8 | \(7p^2\) | \(1\) |

Take real integral coefficients \(u,v,w\) of \(B\) at three. With \(u=w=1\) and \(v\) as above the first two equations below hold modulo three, and the third modulo nine.
\[
        2uv+nw^2=1,\qquad 2uw+v^2=0,\qquad
        L(u^3+nv^3+n^2w^3-3nuvw)=p^2 .
\]
At precision \(3^i,3^i,3^{i+1}\), \(i\ge1\), add \(3^i\) times an integral vector. The first two correction rows are the gradients modulo three. The last row uses the gradient divided by three, integral since each derivative is divisible by three. In the last equation the quadratic Taylor term is divisible by \(3^{2i+1}\), the cubic term by \(3^{3i}\). Both vanish modulo \(3^{i+2}\). The resulting three by three system is invertible over \(\mathbb F_3\) for each row of the table. [Linear correction and precision gain](Dec26TriStep.lean) · [Induction](Dec26TriReal.lean)

## Clearing the factor globally

At \(p^2=Q(C)^2\), take \(e\in E\) with \(e\equiv1\bmod C^2\) and \(e\equiv0\bmod\bar C^2\). For a root \(r^3\equiv n\bmod p\) set \(B=1-e+e(\theta-r)\). The norms of \(e,1-e\) vanish modulo \(p^2\). The two nonconstant coefficients of \(B\bar B\) are thus \(1,0\bmod p^2\). Also \(C\mid NB\), since evaluating \(B\) at \(r\) gives \(1-e\). This treats all factors, with multiplicities, using only the one root. [Split input](Dec26TriSplit.lean)

At all remaining primes in the required precision, where three is a unit, the vector of coefficients \(((1-2n)/3-(1+n)\omega/3,1,\omega)\) already has both nonconstant coefficients correct. Combine by [CRT](Dec26TriGlue.lean) and use the effective lift preserving coefficients modulo \(3^k p\). This preserves both the divisibility by \(C\) and the prescribed cubic norm modulo \(3^k\), proving (1).
