# How close can a compatible sequence come to the recovery bound?

Use \(F(x)=x_1^3+x_2^3+x_3^3\), the maximum norm and
\(Q_j=2^j\prod_{h=1}^j(1+v_2(h))\) as in [Stride](Dec29Stride.md).
Let \(\mathcal V_n\) consist of all sequences \(T=(T_j)_{j\ge0}\)
of integer triples with
\[
       T_{j+1}\equiv T_j\bmod Q_j,\qquad F(T_j)\equiv n\bmod Q_j^2
       \qquad\text{at every }j .
\]
Write \(B_c(T)\) for the condition
\[
          \|T_j\|\le Q_j2^{\lfloor j/c\rfloor}
              \qquad\text{for all sufficiently large }j .
\]

The following equivalences hold for every \(n\in\mathbb Z\), with
\(c\) ranging over the positive integers.
\[
\begin{aligned}
 n\not\equiv4,5\bmod9
   &\quad\Longleftrightarrow\quad
        \forall c\ \exists T\in\mathcal V_n\quad B_c(T),\\
 \exists x\in\mathbb Z^3,\ F(x)=n
   &\quad\Longleftrightarrow\quad
        \exists T\in\mathcal V_n\ \forall c\quad B_c(T).
\end{aligned}
\]
These are [fixed and simultaneous](Dec29SpliceThreshold.lean) in
the Lean namespace ThreeCubesResearch.Splice. The second equivalence
is [recovery](Dec29StrideCriterion.lean) and the constant sequence.
In the first equivalence the necessary condition follows already at
\(j=8\), since \(3\mid Q_8\) and each cube is \(0,\pm1\bmod9\).

Here is an unconditional construction proving the other direction.
It gives solutions at **every depth for the same moduli** with any
specified positive exponential allowance, including arbitrarily small
ones. The starting depth of the size bound can depend on \(n,c\).
The quantifier exchange between the two lines above remains open.

## A chord with two coprime denominators

The case \(n=0\) is immediate. Put \(L=4c+4\). Apply the unconditional
[finite_avoidance](UniformPrimeDenominatorTheorem.lean) with \(6L!\).
There exist \(A=(X,Y,Z)\) and \(D\) over the integers with
\[
 F(A)=nD^3,\qquad |D|>1,\qquad \gcd(D,6L!XYZ)=1.
\]
For triples set \([U,V]=\sum U_i V_i^2\). Take
\[
 V=(Y^2+nD^2,-X^2,0),\quad l=X^2,\quad
 f=F(V)-nl^3,\quad t=-3([A,V]-nDl^2),\qquad
 (R,E)=f(A,D)+t(V,l).
\]
The choice \([V,A]=nlD^2\) makes the line tangent to the homogeneous
cubic at \((A,D)\). Expansion gives
\[
 F(R)=nE^3,\qquad [R,A]=nED^2.
\]
Also \(E\equiv3X^3YZ^3\bmod D\), using \(X^3+Y^3\equiv-Z^3\bmod D\).
In particular \(E\ne0\) and \(\gcd(D,E)=1\).

Whenever \(aD+bE=1\) we have the exact formula
\[
             F(aA+bR)-n=3ab^2([A,R]-nDE^2).                         \tag{1}
\]
[Chord identities](Dec29SpliceGeometry.lean) · [Choice of direction](Dec29SpliceSource.lean)

## Bounding the part of the modulus supported on the denominator

Factor \(Q_j=G_j B_j\), putting into \(B_j\) precisely the full
prime powers of \(Q_j\) whose primes divide \(D\). Both factors form
divisibility chains. The primes of \(D\) all exceed \(L\).
Only \(h\) divisible by \(2^L\) can contribute any of the factor
\(1+v_2(h)\) to \(B_j\). Writing \(M=\lfloor j/2^L\rfloor\) gives
\[
  B_j\le\prod_{k=1}^M 2^{L+v_2(k)}
       =2^{LM+v_2(M!)}\le2^{(L+1)M}\le2^{\lfloor j/(2c)\rfloor}.
\]
The last estimate uses \(2c(L+1)\le L^2\le2^L\).
[Factor extraction](Dec29SpliceCut.lean) · [Divisibility chains](Dec29SpliceParts.lean)

## Interpolating the two points

For each \(j\) write \(G=G_j,\ B=B_j\). The integers \(DB^2\)
and \(EG\) are coprime. Choose
\[
          uDB^2+vEG=1,\qquad |u|\le |E|G,\qquad |v|\le |D|B^2+1 .
\]
Reducing the first coefficient modulo \(EG\) suffices.
Take \(a_j=uB^2,\ b_j=vG\) and \(T_j=a_j A+b_j R\). Formula (1)
gives \(Q_j^2\mid F(T_j)-n\). To see compatibility, the changes
in \(a_j,b_j\) satisfy \(D\Delta a+E\Delta b=0\).
We have \(B^2\mid\Delta a,\ G\mid\Delta b\). Coprimality therefore
gives \(GB^2\mid\Delta a,\Delta b\).
[Small coefficients](Dec29SpliceWeights.lean) · [Compatibility](Dec29SplicePick.lean)

Finally, for every coordinate \(i\),
\[
    |T_{ji}|\le\big(|E||A_i|+(|D|+1)|R_i|\big)\, Q_j B_j .
\]
The factor in parentheses is fixed independently of \(j\), so the
estimate on \(B_j\) proves \(B_c(T)\) for this sequence.
[Interpolation](Dec29SpliceCombine.lean) · [Conclusion](Dec29SpliceThreshold.lean)

The construction uses the tangent root for primes away from \(D\)
and the other root at primes of \(D\). The extra factor \(B_j\)
pays for imposing twice the precision at those latter primes. Making
it small by increasing \(L\) changes the starting point \(A/D\).
This is why the construction alone gives no common sequence.
