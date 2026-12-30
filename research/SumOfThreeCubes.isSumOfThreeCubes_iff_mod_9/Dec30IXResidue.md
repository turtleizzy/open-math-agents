# A three-block multiplicity bound

**Lean theorem.** Let \(p>2\) be a prime, \(K\) any characteristic-zero field, and \(A,B,F\in K[X]\). Suppose \(F\ne0\),
\[
      \deg A,\deg B,\deg F\le p-2,\qquad F\mid X^d A B
\]
for some \(d\ge0\). Then the polynomial
\[
                  X^{2p}A+B-X^p F
\]
cannot have a nonzero root of multiplicity at least \(2p\). In particular, no squarefreeness or coprimality assumptions are needed on the factors. The prime in this theorem is free to choose, unrelated to any prime used to form a characteristic-zero leading reduction.

Here is the [Lean statement and proof](Dec30IXResidueMain.lean), including the arbitrary-root version. All the needed mixed-characteristic arguments are included in its imports. The result applies equally to roots over an extension field by passing to that field.

## Proof

By scaling \(X\) we can assume the root is \(1\). Put \(Z=X-1\). Choose a valuation ring \(R\) of \(K\) in which \(p\) is a nonunit. Such a ring exists by domination of the prime ideal \((p)\) of the copy of the integers. Divide the triple by a coefficient of maximal valuation in the multiplicative convention. All coefficients now belong to \(R\), with at least one a unit. Contact of order \(2p\) at \(1\) continues to hold over \(R\), since the divisor \(Z^{2p}\) is monic.

First work in \(R/(p)\), which need not be a field. By Frobenius,
\[
             X^{2p} A+B-X^p F
         \equiv A+B-F+ Z^p(2A-F)\pmod{Z^{2p}} .
\]
The blocks have degree below \(p\), so \(2A=F=2B\) in this quotient. In particular \(F\) has nonzero reduction over the residue field \(k\) of \(R\), since that field has odd characteristic. We can write
\[
       2A-F=pU,\qquad 2B-F=pV,\qquad X^p-1-Z^p=pL
\]
over \(R\). Then \(U,V\) still have degree at most \(p-2\). Also \(F\mid X^d UV\) over \(K\) and hence over \(R\) by Gauss's lemma, since \(F\) has a unit coefficient.

Multiply the contact polynomial by two and subtract \(Z^{2p} F\). The result is
\[
            p\left(X^{2p}U + V + 2Z^p L F + p L^2 F\right).
\]
The parenthesized polynomial is therefore divisible by \(Z^{2p}\) over \(R\) as well. Reducing it now in \(k\) and using Frobenius again gives
\[
         U+V+2Z^p(U+L F)\equiv0\pmod{Z^{2p}} .
\]
We use the same letters for reductions. Thus \(V=-U\), \(F\mid X^d U^2\), and
\[
                    Z^p\mid U+L F,\qquad 1-XL'=Z^{p-1}.
\]
The last identity follows by differentiating \(pL=X^p-1-Z^p\) in characteristic zero before reduction, obtaining \(L'=X^{p-1}-Z^{p-1}\).

Every prime divisor of \(F\) divides \(XU\). The product rule therefore gives \(F\mid XUF'\), even for repeated factors. Write \(FT=XUF'\), so \(\deg T\le\deg U\). Consider
\[
              N=F+XU'-T = F(1-XL')+X(U+LF)'-(T+XLF').
\]
The first two terms on the right are divisible by \(Z^{p-1}\). For the third use \(F(T+XLF')=X(U+LF)F'\) and the fact that differentiation decreases order at \(1\) by at most one. Thus \(Z^{p-1}\mid N\), forcing \(N=0\) by the degree bound.

But in characteristic \(p\) we have
\[
                      F^{p-1}N=F^p+X(UF^{p-1})'.
\]
At exponent \(p\deg F\) the first term has nonzero coefficient and the second has zero coefficient. This contradiction completes the proof.

The intermediate Lean modules verify the [differential argument](Dec30IXResidueDeriv.lean), [block comparisons](Dec30IXResidueBlocks.lean), [integral lifting](Dec30IXResidueLift.lean), and [local-ring theorem](Dec30IXResidueLocal.lean).

## Reading the test from supports

For Laurent polynomials \(P,Q,S\) with \(S\neq0\) and \(S\mid P Q\) in the Laurent ring, suppose the exponent supports of
\[
                      X^{-p} P,\quad X^p Q,\quad S
\]
all lie in one integer interval of width at most \(p-2\). Then \(P+Q-S\) cannot have order \(2p\) or more at a nonzero point. Indeed translate the three shifted supports by the same integer to make their minimum zero. This produces the polynomials \(A,B,F\) above with \(F\mid X^d A B\) for some \(d\). Multiplication by a monomial does not affect order at the point. This support reformulation is a paper corollary.

In particular the product condition is automatic for a sum of the form
\[
                       X^a U S + X^{-b} V T - S T .
\]
A bound using only the number of available monomials can be weaker by a positive fraction of the total degree. For example, with possible supports \([2m,5m],[-5m,-2m],[-m,m]\) the ordinary support bound is \(8m+2\), while for any prime \(p\) with \(10m+2\le3p\) and \(p\le7m/2\) the shifted union has width at most \(p-2\), proving multiplicity below \(2p\le7m\).

The bound addresses a polynomial comparison occurring in the search for internal changes at cubic factors. It does not by itself give a centered-row estimate or solve the three-cube conjecture.
