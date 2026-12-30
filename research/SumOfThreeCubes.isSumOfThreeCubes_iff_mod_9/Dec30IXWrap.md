# Three blocks with overlapping end residues

**Lean theorem.** Let \(p>3\) be a prime, \(K\) a field of characteristic zero, \(r\in K^\times\), and \(1\le h\le p\). Suppose \(A,B,F\in K[X]\), \(F\ne0\), with
\[
 \begin{gathered}
 \deg A<p+h,\qquad \deg B,\deg F<p-1,\qquad X^h\mid A,\quad X^h\mid F,\\
 (X-r)^h\mid B,\qquad F(X-r)^h\mid X^d A B
 \end{gathered}
\]
for some \(d\ge0\), where \(F(X-r)^h\) denotes the product of \(F\) and \((X-r)^h\). Then
\[
                         X^{2p}A+B-X^pF
\]
has multiplicity strictly less than \(2p\) at \(r\).

The [formal statement and proof](Dec30IXWrapMain.lean) include reduction to \(r=1\). Compared with the earlier [three-block bound](Dec30IXResidue.md), this allows the upper end of \(A\) to project onto the lower end of \(B\) modulo \(p\). A repeated contact factor compensates for the resulting extra coefficients.

## Initial reduction

Use the valuation ring and normalization of the earlier proof. Put \(Z=X-1\). Suppose there is contact of order \(2p\) at 1. In the possibly nonreduced quotient modulo \(p\), Frobenius gives
\[
           A+B-F+Z^p(2A-F)\equiv0\pmod{Z^{2p}} .
\]
Thus \(A+B-F=Z^p W\) with \(\deg W<h\), and \(Z^p\mid W+2A-F\). Replacing \(A\) by \(F-B+Z^p W\) in this last divisibility gives \(Z^p\mid W+F-2B\). The degree is below \(p\), so \(W=2B-F\). Consequently
\[
                       2A=F-3W+2X^pW .
\]
As \(X^h\) divides \(A,F,X^p\) and 3 is a unit we obtain \(W=0\) by its degree bound. This recovers \(2A=2B=F\) modulo \(p\).

## First correction

As before \(F\) has a nonzero residue, and we have integral polynomials
\[
      pU=2A-F,\qquad pV=2B-F,\qquad pL=X^p-1-Z^p .
\]
We have \(FZ^h\mid X^d UB\) by the divisibilities on \(AB,B\) and Gauss's lemma. Indeed \(FZ^h\) is primitive and divides \(pX^dUB\). Reducing into the residue field and using \(2B=F\ne0\), cancel \(F\) to get \(Z^h\mid X^dU\), so \(Z^h\mid U\). We also have \(Z^h\mid F\) there.

The same expansion as in the first proof gives
\[
               U+V+2Z^p(U+LF)\equiv0\pmod{Z^{2p}} .
\]
Again \(U+V=Z^p W_1\) with \(\deg W_1<h\), and now \(Z^p\mid W_1+2(U+LF)\). Both \(U,F\) contain \(Z^h\), so \(Z^h\mid W_1\), forcing \(W_1=0\). Thus \(U=-V\), and its degree is below \(p-1\). The [differential obstruction](Dec30IXResidueDeriv.lean) of the earlier proof applies without further changes.

The [block comparisons](Dec30IXWrapBlocks.lean) and [local lifting argument](Dec30IXWrapLift.lean) verify these steps.

## Reading the bound from supports

Here is a paper corollary for Laurent polynomials \(P,Q,S\). Suppose \(S\ne0\), \((X-r)^q\mid Q\) and \(S(X-r)^q\mid PQ\) in the Laurent ring, with \(q>0\). Consider the three shifted supports
\[
                    X^{-p}P,\qquad X^p Q,\qquad S .
\]
Suppose each of the two unions with the third support has width at most \(p-2\). Suppose the full span is strictly less than \(p+q\), and that the second support is leftmost and the first rightmost whenever the span exceeds \(p-2\). Then \(P+Q-S\) cannot have multiplicity at least \(2p\) at \(r\).

Indeed translate all shifted supports by a common monomial to start at zero. Call the resulting polynomials \(A,B,F\). Laurent divisibility yields the needed divisibility up to an extra power \(X^d\). If the span is at most \(p-2\), apply the earlier theorem. Otherwise the span is \(m=\deg A\ge p-1\). Take \(h=m-p+2\) if \(m=p-1\), and \(h=m-p+1\) if \(m\ge p\). Then \(1\le h\le q\) and \(X^h\) divides both \(A,F\) by their joint width bound. Also \(h\le\deg F\le p-2\), since \(F\ne0\). The new theorem gives the conclusion.
