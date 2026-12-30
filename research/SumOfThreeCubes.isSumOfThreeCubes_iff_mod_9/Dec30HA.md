# A fixed list of compatible rows

The [choice theorem](Dec30HAChoice.lean) and the stronger
[simultaneous guarantee](Dec30HAGuarantee.lean) are Lean proofs.
They use the earlier [quadratic chord](Dec29QuadLift.md) construction.
The choice of local points differs from that in the paper
[tangent-plane construction](Dec30BAAnchor.md).

For \(n\in\mathbb Z\), write \(F(x,y,z)=x^3+y^3+z^3\). A compatible
row \(T\) assigns an integer triple to each positive modulus and satisfies
\[
 F(T(q))\equiv n\pmod {q^2},\qquad
 T(q)\equiv T(b)\pmod b\quad (b\mid q).
\]
Use the maximum norm. The following are equivalent.

* \(n\not\equiv4,5\bmod9\).
* There are two compatible rows \(T_0,T_1\) and \(C>0\) such that for
  every \(q>0\),
  \[
    \min_{0\le i<2}\|T_i(q)\|_\infty^4 \le C^4 q^5.
  \]
* There is an infinite sequence of compatible rows with the simultaneous
  guarantee below.

For any finite set \(I\) of row indices, fix a positive constant \(C_I\).
Take any finite set \(S\) of positive integers, any finite set \(P\)
of primes and positive integers \(m,r\). If
\[
         |I|>|S|\left\lfloor\frac{m-1}{r}\right\rfloor+|P|,
\]
then a **single** \(i\in I\) works on all products \(q\) of powers of
elements of \(S\), multiplied by any integer supported on \(P\).
The bounds are
\[
   \|T_i(q)\|_\infty^{2m}\le C_I^{2m} q^{2m+r},
   \qquad \|T_i(b)\|_\infty\le C_I b
                  \quad\text{if \(b\) is supported on \(P\)}.
\]
In particular, the first \(k+1\) rows suffice at exponent \(5/4\)
for \(k\) supplied moduli and every product of their powers. At a
single modulus the first \(m\) suffice for exponent \(1+1/(2m)\).
These statements also hold with any fixed collection of the given
number of indices in place of the initial segment.

## Proof

At \(n=0\) use zero rows. Otherwise
[finite avoidance](UniformPrimeDenominatorTheorem.lean) and
[quadratic lifting](Dec29QuadLiftUniversal.lean) give
[a sequence](Dec30HASeries.lean) with pairwise coprime absolute
denominators \(D_i>1\). At every positive \(q\), let
\[
      B_i(q)=\prod_{p\mid D_i}p^{v_p(q)}.
\]
The lift of row \(i\) has size at most \(C_i q\lfloor\sqrt{B_i(q)}\rfloor\).
The [canonical factors](Dec30HAPart.lean) are completely multiplicative
and their product over any finite set of indices divides \(q\).

For one \(s\in S\), let \(J\subseteq I\) consist of the indices with
\(B_i(s)^m>s^r\). If \(J\ne\varnothing\), then
\[
            s^{r|J|}<\prod_{i\in J}B_i(s)^m\le s^m.
\]
Thus \(|J|\le\lfloor(m-1)/r\rfloor\).
[Discard](Dec30HACount.lean) these indices for each \(s\in S\).
For each \(p\in P\) discard the at most one further index with
\(p\mid D_i\). A [remaining index](Dec30HASelect.lean) satisfies
\(B_i(s)^m\le s^r\) on every generator and \(B_i(b)=1\) on \(P\)-supported
integers. Complete multiplicativity gives the result by
[raising the height estimate to power \(2m\)](Dec30HAHeight.lean).
Necessity follows from any row at \(q=3\).

This settles the simultaneous height bounds in the absence of any
lower bound on the polar lattice. The winning index can depend on \(S\)
and \(P\). It remains open to produce even one compatible row with a
single bound \(C q^{4/3}\) at all moduli for every admissible \(n\).
