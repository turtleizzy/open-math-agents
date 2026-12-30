# A common cube and simultaneous exact norm rows for product arrays

Put \(Q(a,b)=a^2-ab+b^2\). For every nonzero integer \(n\) with
\(n\bmod9\notin\{4,5\}\), we construct arbitrarily large \(|z|\)
for which many prescribed coefficients \(h\) work simultaneously in
\[
 z^3+h^3 Q(a_h,b_h)=n,\qquad a_h+b_h\equiv1\pmod m.       \tag{1}
\]
The coefficients are fixed before the arbitrary nonzero modulus \(m\).
The product families below include infinitely many powers of a single
prescribed prime. Each finite subset works at one common integer \(z\)
which can depend on that finite subset and on \(m\).

For \(x_h=h a_h,\ y_h=h b_h\), we get
\[
 z^3+hQ(x_h,y_h)=n,\qquad hm\mid x_h+y_h-h.
\]
This rescaling is checked in [Joint.scaled](Dec30NXCommonPlain.lean).
If any row has \(a_h+b_h=1\), it gives an integer three-cube solution.
**That equality remains open.** A large common modulus by itself gives
no bound on the size of the pair sum.

## Coefficients

A positive integer is eligible if each prime factor \(p\) satisfies
\[
 p\equiv1\pmod3,\qquad p\nmid n,\qquad n\text{ is a cube in }\mathbf F_p .
\]
The number 1 is eligible. There are arbitrarily large eligible primes.
Indeed take \(t=\max(4,H)!\) and a prime factor of \(1+27 n^2t^6\).
It exceeds \(H\), the residue \(-3nt^2\) cubes to \(n\), and \(9nt^3\)
squares to \(-3\). See [arbitrarily_large](Dec30NXCommonLarge.lean).

[Common.criterion](Dec30NXCommonCriterion.lean) proves that admissibility
of nonzero \(n\) is equivalent to the following property. There is a
sign \(\sigma\in\{1,-1\}\) with the stated conclusion for all the choices
below.

* Choose any sequence of column width bounds \(d_0,d_1,\ldots\) of
  nonnegative integers. Set \(r_j=1+\prod_{\ell=0}^j d_\ell\). With the
  cutoff \(C\) of [the finite-field estimate](Dec30NXStep.md), put
  \[
    B_j=\max(4,|n|,C(r_j,3r_j)),\qquad E_j=(B_j^{24})!.
  \]
* Take arbitrary nonnegative multiples \(e_j\) of \(E_j\). Choose an array
  of eligible integers \(a_{ij}\) with finitely many rows and at most
  \(d_j\) distinct entries in each column \(j\).
* For every prefix length \(k\), equation (1) holds for all the
  coefficients
  \[
     h_i=\sigma\prod_{0\le j<k}a_{ij}^{e_j}
  \]
  at a common \(z\) of arbitrarily large absolute value. Shared primes,
  distinct powers of the same prime, repeated columns and repeated rows
  are all permitted.

In particular, [ArrayRows.products](Dec30NXCommonProducts.lean) takes
\(d_j=2\), with entries chosen from \(1,f_j\) for an arbitrary sequence
of eligible bases \(f_j\). Every subset of \(\{0,\ldots,k-1\}\) gives a
row, so the same \(z\) handles **all** subset-products
\(\sigma\prod_{j\in S}f_j^{e_j}\), including the empty product.
For a constant eligible prime base \(p\), this gives arbitrarily large
prescribed powers with only one prime in the support of any coefficient.

## How the proof works

We choose the sign so that \(\sigma n\) lies in \(0,1,2,6\bmod9\).
It suffices to prove the result with that target and positive sign,
then negate \(z\) and the coefficients if necessary. Write \(n\) for
the adjusted target. Work in
\(E=\mathbf Z[\omega]\), \(\omega^2+\omega+1=0\), with
\(F(a+b\omega)=a+b\) and \(Q(A)=A\overline A\).

**Orientation.** For each split prime \(p\) fix one reduction
\(E\to\mathbf F_p\). Represent \(p\) by an Eisenstein norm using
[SplitPrimeDouble.oriented_norm](SplitPrimeDouble.lean).
Choose the generator or its conjugate to be nonzero under the fixed
reduction. If both vanished, its trace would vanish, contradicting
primitivity at \(p>3\). The resulting [oriented representatives](Dec30NXCommonEligible.lean)
are closed under all products and powers. Any such product \(P\)
with \(p\mid Q(P)\) has imaginary coordinate nonzero modulo \(p\).
For each positive coefficient write \(h_i=Q(V_i)\) using products of
the oriented representatives of its entries.

**The sparse primes.** If \(p\le B_j\) and \(Q(A)\) is a unit modulo \(p\),
then \(A^{e_j}\equiv1\bmod p^{12}E\). There are at most \(p^{24}\) classes
and a repeated power can be cancelled, proving [periodicity](Dec30NXCommonPeriod.lean).
For each prime \(p\) dividing no row norm, either all \(V_i\) are 1
modulo \(p^{12}E\), or
\[
 p>4,\quad p\nmid n,\quad p>C(r,3r),\quad
 |\{1\}\cup\{Q(V_i)\bmod p\}_i|\le r
\]
for some \(r\). Indeed each new column either leaves the preceding
residues unchanged, including the near-one case, or \(p>B_j\) and there
are at most \(r_j-1\) distinct full prefix products.
See [sparse_product](Dec30NXCommonSparse.lean).

**A local model.** Duplicate all rows, put \(U_i=V_i^3\),
\(P=\prod_i U_i\), \(P_i=\prod_{j\ne i}U_j\).
For a modulus \(L=p^k\) seek \(Z,W,R_i\in E\), \(s\in\mathbf Z\) with
\[
 \begin{split}
 Z&\equiv W\prod_i R_i,\qquad F(PZ)\equiv1,\qquad s^3+Q(PZ)\equiv n,\\
 F(P_i Z\overline R_i^{\,2})&\equiv Q(R_i)\pmod L .
 \end{split}
\]
Require \(p^3\nmid s,\ p^2\nmid Q(Z)\), each \(Q(R_i)\) a unit,
and \(W,R_i\) to be cubic norm images in the precise sense that
\(27A\equiv u^3+nv^3+n^2w^3-3nuvw\bmod LE\) for some \(u,v,w\in E\).
At \(p\nmid3n\) every norm-unit is such an image, by
[the earlier simultaneous lift](Dec30NXSync.md).

**Rotations.** The last congruence for \(B=P_iZ=a+b\omega\),
\(R_i=u+v\omega\), is
\[
 (a-2b-1)v^2+(-4a+2b+1)uv+(a+b-1)u^2\equiv0.
\]
It has discriminant \(3(4Q(B)-1)\). When \(p>4\), \(B\ne0\bmod pE\)
and the discriminant is a nonzero square, there is a simple projective
root with unit norm. The two distinct roots cannot both be zeros of
\(Q\), as that would force \(a=b=0\). It therefore lifts to every power
by [finite_aim](Dec30NXCommonRaise.lean). Since \(F(PZ)=1\bmod p\),
none of the \(P_iZ\) can vanish modulo \(pE\).

Three cases construct the model.

1. If \(p\) divides a row norm, then \(p>4\) splits and \(n\) is a unit
   cube modulo \(p\). Duplication ensures all \(Q(P_i)\) vanish modulo \(p\).
   Write \(P=a+b\omega\) and take \(Z=c(1-\omega)\) with
   \(3bc\equiv1\bmod L\). This gives \(F(PZ)\equiv1\) and all the
   discriminants are \(-3\bmod p\). Lift \(s^3=n-Q(PZ)\) from the
   unit root. See [saturated](Dec30NXCommonSaturated.lean).
2. In the large-prime case with no row norm divisible by \(p\), apply
   [Step.discriminants](Dec30NXStepValues.lean) to \(\{1\}\cup\{h_i\}\).
   It gives \(s\ne0,\ D=n-s^3\ne0\) and \(4D=h(h^2+3t_h^2)\)
   with \(t_h\ne0\) for every such \(h\), all in \(\mathbf F_p\).
   Set \(PZ\equiv X=x+(1-x)\omega\bmod LE\) using
   \(x=(1+t_1)/2\bmod p\). Then \(Q(X)\equiv D\bmod p\).
   The \(i\)-th discriminant equals \(9(t_{h_i}/h_i)^2\bmod p\).
   Again lift \(s\) from a unit root. This is
   [ordinary_cube](Dec30NXCommonRegularCube.lean).
3. If all \(V_i\equiv1\bmod p^{12}E\), use the
   [single-mark construction](Dec30NXSolid.md) with precision
   \(p^{k+12}\). Its pair \(X=x+(1-x)\omega\) can be chosen with
   \(p^4\nmid1-2x\). In a critical residue, \(p\) is odd and \(Q(X)\)
   is a unit. If \(p\ne3\) and the cube root is zero modulo \(p\),
   shifting \(x\) by 3 gives the simple cube root \(-3\bmod p\).
   A further lift keeps \(p^2\nmid Q(X)\). In the other critical cases
   shift \(x\) by \(p^3\). At 3 the critical norm is \(7\bmod9\), so
   the cube residue is \(8\bmod9\). See [ready](Dec30NXCommonReady.lean).
   Solve \(PZ\equiv X\), hence \(P_iZ\equiv X\bmod p^{12}E\).
   With \(u=1\) the linear coefficient of the rotation polynomial is
   congruent to \(3(1-2x)\bmod p^{12}\), so has valuation at most four.
   The constant term vanishes modulo \(p^{12}\). A
   [rescaled quadratic lift](Dec30NXCommonNearQuad.lean) gives
   \(v\equiv0\bmod p^3\). Every element \(1\bmod p^3E\) is a cube
   modulo \(p^kE\), [including at 3](Dec30NXCommonCube.lean).
   Thus multiplication or division by \(P,\prod_i R_i\) preserves the
   required cubic norm image of \(X\). See [base](Dec30NXCommonBase.lean).

**Globalization.** Put \(B=|3nm Q(P)|\). Combine the prime-power models
at \(L=B^{30}\) by CRT. Lift \(W,R_i\) to global representatives
congruent modulo \(B^{25}\) so every new prime in their norms outside
\(B\) admits \(n\) as a cube. This uses the cubic norm image conditions
and the same global construction as [Sync.realize](Dec30NXSync.md).
Put \(Y=PW\prod_iR_i\). The [patch](Dec30NXCommonPatch.lean) supplies
\(T\equiv1\bmod BE\) and \(z\) with arbitrarily large \(|z|\) and
\[
 z^3+Q(YT)=n .
\]
The local valuation bounds and \(Q(P)\mid B\) allow the patch to treat
the factors of \(Q(Y)\) supported on \(B\).
Take \(X_i=P_iWT\overline R_i\prod_{j\ne i}R_j\).
Then \(Q(YT)=h_i^3Q(X_i)\), and multiplying \(X_i\) by the norm-unit
\(Q(R_i)\) gives \(P_iWT\overline R_i^{\,2}\prod_jR_j\).
The rotation congruence now yields \(F(X_i)\equiv1\bmod m\)
by cancellation. See [from_models](Dec30NXCommonGlobal.lean) and
[finite_rows](Dec30NXCommonFinite.lean).

The converse follows by taking \(m=9\). Each row gives
\(n\equiv z^3+(h a_h)^3+(h b_h)^3\bmod9\).

## Verification

The 39 Lean modules beginning with Dec30NXCommon and the 18 beginning
with Dec30NXStep were compiled using Lean 4.33.1 with one worker.
The axiom reports for Common.criterion, Common.Joint.scaled,
Common.ArrayRows.products and Step.discriminants in namespace
ThreeCubesResearch.NX list only propext, Classical.choice and Quot.sound.
