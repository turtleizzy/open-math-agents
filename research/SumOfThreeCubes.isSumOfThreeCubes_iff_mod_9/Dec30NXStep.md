# A finite-field estimate for common discriminants

[Step.discriminants](Dec30NXStepValues.lean) gives the local flexibility used
in [the product-array theorem](Dec30NXCommon.md). All statements below are
proved with elementary auxiliary polynomials. The proof does not assume a
point-count estimate.

Fix integers \(r,d\ge 0\) and put
\[
 R=2^r(2+2d),\quad b=R+1,\quad t=2R+1,\qquad
 a=t(b+td+1)+1.
\]
The [explicit cutoff](Dec30NXStepSize.lean) is
\[
 C(r,d)=2a+d+t+2+t(d+4)2^r .
\]
For a prime \(p>\max(4,C(r,3r))\), any \(N\in\mathbf F_p\), and any set
\(S\subseteq\mathbf F_p^\times\) of at most \(r\) elements, there exists
\(z\in\mathbf F_p^\times\) with \(N-z^3\ne0\) and
\[
 \forall h\in S,\quad \exists u_h\in\mathbf F_p^\times,\qquad
 4(N-z^3)=h(h^2+3u_h^2).
\]
The same \(z\) works for all \(h\). This is useful even when different
\(h\)'s have the same cube.

## One polynomial

Suppose \(f\in\mathbf F_p[X]\) has degree at most \(d\), has a root of odd
multiplicity over the algebraic closure, and \(p>C(r,d)\).
Write \(k=(p-1)/2\), and let \(\chi\) denote the quadratic character,
extended by zero. We claim
\[
 t\sum_x\chi(f(x))\ \ge -(2+2d)p .
\]
Use a polynomial \(G-Hf^k\), where both \(G,H\) have the form
\[
 \sum_{0\le i<a,\ 0\le j<b} c_{ij}X^i(X^p)^j.
\]
The grid of coefficients is over the algebraic closure. The \(ab\) exponents
are distinct since \(a<p\). The \(a\)-th derivatives of \(G,H\) vanish.
For any nonzero polynomial with vanishing \(a\)-th derivative, every root
order, including order zero, is congruent modulo \(p\) to some
\(v\) with \(0\le v<a\). Indeed, if the order is \(pu+v\) with \(v\ge a\),
the leading coefficient in the expansion at that point survives \(a\)
derivatives. See [Step.sparse](Dec30NXStepOrder.lean).

If \(G=Hf^k\) for a nontrivial pair, both are nonzero. At a root of \(f\)
of odd multiplicity \(m\) their orders satisfy
\[
 pu+v=pw+z+km,\qquad 0\le v,z<a.
\]
Doubling gives \(2v+m\equiv2z\pmod p\), impossible since both sides are
in \([0,p)\) and have opposite parity. This proves
[nonvanishing](Dec30NXStepIndependent.lean).

We now force order at least \(t\) at every \(x\in\mathbf F_p\) with
\(f(x)^k=-1\). For \(s=0,k\), start with \(J_{s,i,0}=X^i\) and iterate
\[
 J_{s,i,\ell+1}=fJ'_{s,i,\ell}+(s-\ell)f'J_{s,i,\ell}.
\]
Then \(\deg J_{s,i,\ell}\le i+\ell d\) and
\[
 f^\ell D^\ell\big((X^p)^jX^i f^s\big)
  = f^s(X^p)^jJ_{s,i,\ell}
\]
by [the derivative recurrence](Dec30NXStepJet.lean).
For each \(\ell<t\) we impose the polynomial identity resulting from this
formula for \(G-Hf^k\) after replacing \((X^p)^j\) by \(X^j\) and \(f^k\)
by \(-1\) on the right. These identities cost at most
\(t(a+b+td+1)=2ab-1\) homogeneous linear conditions on \(2ab\)
unknowns. A [nonzero solution](Dec30NXStepKernel.lean) therefore exists.
The replacements hold at every desired \(x\), where \(f(x)\ne0\).
Thus the first \(t\) derivatives starting at derivative zero all vanish
there. Since \(t\le p\), these points have multiplicity at least \(t\).

Writing \(M\) for the number of \(x\) with \(\chi(f(x))=-1\),
[degree counting](Dec30NXStepPrime.lean) gives \(tM\le a+pb+kd\).
As \(t=2b-1\), \(2a+d<p\), and the number of zeros is at most \(d\),
the identity \(\sum_x\chi(f(x))=p-2M-\#\{x:f(x)=0\}\)
gives the [claimed lower bound](Dec30NXStepSum.lean).

## Several polynomials

Let \(f_i\) be at most \(r\) polynomials, every nonempty subproduct having
degree at most \(d\) and a root of odd multiplicity. Expand
\[
 W(x)=\prod_i(1+\chi(f_i(x))).
\]
The empty subproduct contributes \(p\), and the bounds above give
\(t\sum_x W(x)\ge p\) by [Step.weight_lower](Dec30NXStepWeight.lean).
Each summand is between \(0\) and \(2^r\). The zeros of any prescribed
nonzero polynomial of degree at most \(d+4\) account for at most
\(t(d+4)2^r<p\) of this weighted total. Hence some \(x\) outside these
zeros makes all \(f_i(x)\) squares. This more general statement is
[Step.simultaneous](Dec30NXStepSimultaneous.lean).

Finally use the distinct values \(v=h^3\) and
\(f_v(X)=3v(4(N-X^3)-v)\).
Different \(v\)'s give disjoint zero sets and all root multiplicities are
one or three, so the [subproduct hypothesis](Dec30NXStepMany.lean) holds
with \(d=3r\). Exclude zeros of \(X(X^3-N)\prod_v f_v(X)\).
From \(w^2=f_{h^3}(z)\ne0\), take \(u_h=w/(3h^2)\) to finish.

## Verification

All modules beginning with the filename prefix Dec30NXStep were compiled
under Lean 4.33.1 with one worker. The axiom report for
ThreeCubesResearch.NX.Step.discriminants lists only propext,
Classical.choice and Quot.sound.
