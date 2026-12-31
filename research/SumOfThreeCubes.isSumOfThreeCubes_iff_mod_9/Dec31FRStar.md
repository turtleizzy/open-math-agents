# One base and one larger modulus for each small prime

This is an elementary reduction of the signed three-cubes conjecture.
[The final Lean module](Dec31FRCriterion.lean) proves the equivalence
with the exact signed statement from Formal Conjectures. The remaining
assertion is the existence of the finite witnesses at all admissible
levels. The reduction uses no dynamics, density theorem or unproved
arithmetic input.

Put \(F(X)=\sum_{i=1}^3 X_i^3,\ J(X)=(X_i^2)_i\). Use maximum norms.
All vectors in the test are integer triples. Call \(X\) a hit at \(q\)
if \(q^2\mid F(X)-n\).

**Theorem.** An integer \(n\) is a sum of three integer cubes if and
only if there exist integers \(H\ge0,\ M\ge16,\ Q>0\) satisfying
\[
   100(|n|+1)(H+1)\le M,\qquad (M+1)M^{2000}<2^M,\qquad
                     M^{16}\le Q\le 2M^{16}
\]
and the following finite test. Use only the moduli
\[
                 q=Q,\qquad q=Qp^{8\lfloor\log_p M\rfloor}
                                 \quad(p\le M\text{ prime}).
\]
For each \(q\) choose \(X_q,U_q,V_q\) with
\[
\begin{gathered}
  X_q,\ X_q+qU_q,\ X_q+qV_q\text{ all hits at }q,\qquad
  U_q\times V_q\ne0,\\
  \|X_q\|\le2qH,\qquad \|U_q\|,\|V_q\|\le H,\qquad
                           X_q\equiv X_Q\bmod Q .
\end{gathered}
\]
The directions may vary with \(q\). There is no relation imposed
between two larger entries beyond agreement with \(X_Q\).
One successful choice of \(H,M,Q\) suffices.

The test uses \(1+\pi(M)\) moduli, all at most \(2M^{24}\).
It asks for three noncollinear hits with a height allowance linear
in \(q\) times a common \(H\), and uses only a sparse set of large
moduli. [Finite](Dec31FRFinite.md) uses one hit per modulus and
a different height condition.

## Proof in brief

An integral point gives constant \(X_q\). Choose two fixed independent
integral vectors perpendicular to its gradient. The shifted hits follow
by Taylor expansion. Take \(H\) large enough for these vectors and the
point. One may take \(M=s^2\) for all sufficiently large \(s\) and
\(Q=M^{16}\).

For the other direction suppose \(n\) is unrepresented. Then \(n\ne0\).
Write \(W=U_Q\times V_Q\), so \(0<\|W\|\le2H^2\), and
\(a=W\cdot X_Q\). By Taylor expansion and a vector identity,
\[
       3nW\equiv 3aJ(X_Q)\pmod Q .
\]
In particular \(a\ne0\) by size. At any of the larger moduli \(q\),
each of its three hits \(Y\) is congruent to \(X_Q\bmod Q\).
Another Taylor expansion gives
\[
          Q^2\mid9n W\cdot(Y-X_Q).
\]
The right side has absolute value at most \(324|n| H^3 q<Q^2\).
Thus \(W\cdot Y=a\) for all three hits. The normal
\(W_q=U_q\times V_q\) is parallel to \(W\).

Put \(m=p^{4\lfloor\log_p M\rfloor}\) for the prime used at \(q=Qm^2\).
We have \(M^2<m\le M^4\). Applying the first-order identity at \(q\),
multiplying by a coordinate of \(W\), and using parallelism gives
\[
        m^2\mid (W_q)_j\big(3n W_i -3a (X_q)_i^2\big)
\]
for every \(i,j\). Choose a nonzero coordinate of \(W_q\). It has
size \(<m\). As \(m\) is a prime power, for \(D=3a,\ A=3nW\)
we obtain
\[
                F(X_q)\equiv n,\qquad D J(X_q)\equiv A\bmod m .
                                                                  \tag{1}
\]
Here \(3\|A\|\le M^2\) and \(|D|\le M^{20}\).

We recall the elementary rational recovery to clarify the meaning
of (1). [The radical identity](Dec29FXMeshRadical.lean) gives
\(u_i,v_i\in\mathbb Z,\ v_i\ne0\) of polynomial size with
\[
       A_i(u_i-v_i(X_q)_i)\equiv0\bmod m,\qquad
                          D u_i^2=A_i v_i^2 .
\]
For \(A_i=0\) take \(u_i=0,\ v_i=1\). For a nonzero coordinate
the denominator is
\[
       4nD^2 A_i(n^2D^3+A_i^3-A_j^3-A_k^3).
\]
If the last factor vanished, the identity would make the fixed
nonzero integer \(2(n^2D^3-A_j^3)(n^2D^3-A_k^3)\) divisible by
every \(m\). Neither factor can vanish since that would make \(n\)
a rational cube. This divisibility is impossible by size. Indeed
a number divisible by all \(m\) is divisible by every positive
integer through \(M\), and
\(\operatorname{lcm}(1,\ldots,M)\ge 2^M/(M+1)>M^{2000}\).
The same argument makes the squared identities exact after clearing
denominators. All necessary size estimates are checked in Lean.

For \(P_i=u_i/v_i\) we also have \(A\cdot P=nD\), using (1)
after clearing denominators. Thus \(F(P)=n\). If \(|D|>M^2\),
the squared identities give \(|P_i|<1\) for all \(i\) and
\(|A\cdot P|\le3\|A\|\le M^2\), a contradiction.
In particular \(|D|\le M^2\).

If any coordinate \(x/y=P_i\) in lowest terms has a denominator
prime \(p\), then \(y^2\mid D\), so \(p\le M\). At the corresponding
\(m\), equation (1) implies
\[
                       m\mid D(x^2-y^2(X_q)_i^2).
\]
The parenthesis is a unit at \(p\), forcing \(m\mid D\).
This contradicts \(M^2<m\). All coordinates are integral.

## Lean files

All names below are in the namespace `ThreeCubesResearch.FR`.

| File | Main checked result |
|---|---|
| [Whole](Dec31FRWhole.lean) | Prime-power detection and exclusion of a denominator using a local square |
| [Detect](Dec31FRDetect.lean) | Polynomial bounds for rational recovery |
| [Radical](Dec31FRRadical.lean) | Rational coordinate recovery, including zero coordinates |
| [Recover](Dec31FRRecover.lean) | The proportionality tests (1) imply representation |
| [Cross](Dec31FRCross.lean) | Exact plane agreement by three hits |
| [Child](Dec31FRChild.lean) | Cancellation of the larger normal at one prime |
| [Scale](Dec31FRScale.lean) | The size estimates for the explicit moduli |
| [Star](Dec31FRStar.lean) | The implication from the finite test and witnesses from integer points |
| [Criterion](Dec31FRCriterion.lean) | The equivalence for each level and the full quantified reduction |

Lean 4.33.1 reports only `propext`, `Classical.choice` and `Quot.sound`
as axioms of `criterion` and `reduction`. A proof of the finite
test on every signed level outside \(4,5\bmod9\) remains open.
