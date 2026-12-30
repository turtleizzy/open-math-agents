# Excluding two comparable small minima and uniqueness of local data

This paper argument is not Lean verified. It uses the
[marked lattice iteration](Dec30BAStar.md) and, for the application
to three cubes, the Lean-checked
[recurrence on a fixed set of active primes](Dec30QCSurge.md).
We separate the exclusion from the input that produces the two
small minima.

## Exclusion at a sequence of base moduli

Let \(\mathcal P\) be a set of primes avoiding a prime \(\ell\).
Prescribe a primitive column \(P_p\in\mathbb Z_p^3\) for each
\(p\in\mathcal P\). For a positive \(\mathcal P\)-supported modulus
\(q\), put
\[
 L(q)=\{v\in\mathbb Z^3:
       v\in\mathbb Z_pP_p+p^{\operatorname{ord}_p q}\mathbb Z_p^3
                                           \text{ for all }p\mid q\}.
\]
Write \(\lambda_i(q)\) for the Euclidean successive minima of
\(q^{-2/3}L(q)\), of covolume one. Let \(S_0\subseteq\mathcal P\)
be a fixed set of 52 primes at each of which the coordinates of
\(P_p\) are independent over \(\mathbb Q\). Let \(u\) be a primitive
row over \(\mathbb Z_\ell\).

Suppose there are base moduli \(Q_j\) supported on \(\mathcal P\)
and a constant \(D\) with
\[
             \lambda_2(Q_j)\to0,\qquad
             \lambda_2(Q_j)\le D\lambda_1(Q_j).                 \tag{1}
\]
Suppose also that for each integer \(e\ge1\) there is \(\delta_e>0\)
such that for every \(j\), every \(S_0\)-supported \(b\), and every
integral \(v\),
\[
 v\in L(Q_j b),\qquad \|v\|_2<\delta_e (Q_j b)^{2/3}
                  \quad\Longrightarrow\quad uv\in\ell^e\mathbb Z_\ell.
                                                               \tag{2}
\]
Then for some fixed subset \(S\subseteq S_0\) of size 50 and every
sufficiently large real \(x\), there is an \(S\)-supported integer
\(q\in[x/\max S,x]\) with a nonzero \(v\in L(q)\) satisfying
\[
                              \|v\|_2\ll q^{51/100}.             \tag{3}
\]
The implied constant can depend on the given data and one fixed
base modulus. In particular any recurrence excluding (3) rules out
the conjunction of (1) and (2).

To prove this, temporarily write \(Q=Q_j\) and let \(B\) have columns
a positively oriented integral basis for \(L(Q)\). Use the following
data for the iteration:
\[
   g=Q^{-2/3}B,\quad |w|=\|g w\|_2,\quad
   P'_p=B^{-1}P_p\ (p\in S_0),\qquad u'=uB .                   \tag{4}
\]
Here \(\det B=Q^2\) so \(g\in\mathrm{SL}_3(\mathbb R)\), and \(u'\)
is primitive since \(\ell\nmid Q\). For
\(a=\operatorname{ord}_p Q\), the columns of \(B\) locally span
\(\mathbb Z_pP_p+p^a\mathbb Z_p^3\), in which \(P_p\) is primitive.
Thus \(P'_p\) is integral and primitive, and independence is preserved
since \(B\) is rational and invertible. The lattice \(L'(b)\) in
the new coordinates satisfies exactly
\[
                               B L'(b)=L(Qb).
\]
In fact locally at \(p\in S_0\) one has
\(B(\mathbb Z_pP'_p+p^h\mathbb Z_p^3)=
\mathbb Z_pP_p+p^{a+h}\mathbb Z_p^3\). At other primes the base
lattice is unchanged. Thus (2) gives the hypothesis of the
[uniform estimates](Dec30BAStarUniform.md) for all \(b\), in the
metric (4) and with the **same** thresholds \(\delta_e\).

For each sufficiently late \(j\) let
\(\varepsilon=\lambda_1(Q)<1\). Choose two independent integral
columns in the new coordinates of lengths at most \(\lambda_1(Q)\)
and \(\lambda_2(Q)\) respectively. Let \(c\) be a primitive integral
normal to their plane and \(C=\|c g^{-1}\|_2\). The covolume of the
primitive plane lattice is \(C\). Therefore its area is bounded by
the area of the chosen pair, giving
\[
                            C\le D\varepsilon^2\to0 .           \tag{5}
\]

Take \(L_0\) to be the maximum of the starting constants in
[the iteration](Dec30BAStar.md) over the finitely many 50-element
subsets of \(S_0\), and \(M=L_0\max(1,D)\). We claim that at most
two of
\[
                  E_p=p^{\operatorname{ord}_p(cP'_p)}
                                   \quad(p\in S_0)
\]
can be \(\le M\) for large \(j\). If three are this small, take \(A\)
to be their product. The plane \(\ker c\) is matched throughout \(A\)
with equality of depths at those three primes. Also \(A\le M^3\).
The rank-two lattice \(L'(A)\cap\ker c\) has covolume \(AC\)
and first minimum at least \(\varepsilon\). Its normalized first
minimum is therefore at least \((M^3D)^{-1/2}\).
Apply the [uniform plane estimate](Dec30BAStarUniform.md#plane-estimate)
on \(S_0\) with \(\eta=(2\sqrt{M^3 D})^{-1}\). Its constant \(K\) is
fixed after \(M,D\) have been chosen, and \(A/C^3\to\infty\) by (5).
The required thinness contradicts this lower bound. This proves
the claim without making any relation between the constants of the
two applications.

Now choose **one** sufficiently late \(j\), and any 50 primes \(S\)
whose \(E_p>M\). These satisfy (2) of the iteration since \(C\le1\)
and \(C/\varepsilon^2\le D\). Apply that result in the fixed metric
(4). For each sufficiently large \(x\) it gives \(q\) in the stated
interval and a nonzero \(w\in L'(q)\) with \(|w|\ll q^{51/100}\).
Then \(v=B w\in L(Qq)\subseteq L(q)\) is nonzero and satisfies (3),
since \(\|v\|_2=Q^{2/3}|w|\) and \(Q\) is now fixed.

## Uniqueness for critical rows

Let \(F(X)=\sum_iX_i^3\), \(J(X)=(X_i^2)_i\), and suppose a signed
integer \(n\) has no representation as three signed integral cubes.
For each of two families \(T_i(q)\), \(i=1,2\), of integral columns
at every positive modulus assume
\[
 b\mid q\ \Longrightarrow\ T_i(q)\equiv T_i(b)\pmod b,\qquad
 q^2\mid F(T_i(q))-n,\qquad \|T_i(q)\|_\infty\le C q^{4/3}.
\]
The constants can be increased to absorb finitely many height
exceptions. Put \(U_{i,p}=\lim_h T_i(p^h)\in\mathbb Z_p^3\).
Each \(F(U_{i,p})=n\). Suppose \(\mathcal P\) consists of primes
outside \(3n\) where the two local points agree. We may use any
subset of such primes. At these primes put
\(P_p=J(U_{1,p})=J(U_{2,p})\), which is primitive since \(p\nmid n\).

**Consequence.** If \(\mathcal P\) contains 52 primes where the
gradient coordinates are independent over \(\mathbb Q\), and there
is a sequence (1) supported on \(\mathcal P\), then the two local
points agree at every prime.

Indeed suppose they differ at \(\ell\), necessarily outside
\(\mathcal P\). Write
\[
             U_{1,\ell}-U_{2,\ell}=\ell^a u^{\mathsf T}
\]
with \(a\ge0\) and \(u\) primitive. For every \(v\in L(q)\) at a
\(\mathcal P\)-supported \(q\) and every \(h\ge0\),
\[
         q^2\mid v^{\mathsf T}\big(T_1(q\ell^h)-T_2(q\ell^h)\big).
\]
For each \(p\mid q\), write \(b=\operatorname{ord}_p q\). Both
representatives are congruent to the common point modulo \(p^b\).
Taylor expansion gives their difference paired with \(3P_p\)
divisible by \(p^{2b}\). Since \(p\ne3\), the reduction of \(v\)
to a multiple of \(P_p\) modulo \(p^b\) yields the displayed claim.

In fact the mark satisfies a cubic estimate
\[
                     |u v|_\ell\le
            (2\sqrt3 C)^3\ell^{a+4}
            \left(\frac{\|v\|_2}{q^{2/3}}\right)^3 .          \tag{6}
\]
For finite \(j=\operatorname{ord}_\ell(u v)\), take \(h=a+j+1\).
The integer in the divisibility above has exact \(\ell\)-adic
valuation \(a+j\) by compatibility. It is nonzero, so
\[
 q^2\ell^{a+j}
    \le 2\sqrt3 C\|v\|_2(q\ell^{a+j+1})^{4/3}.
\]
Cubing after division proves (6), and the case \(u v=0\) is
automatic. Thus (2) holds for suitable \(\delta_e\), uniformly over
the whole family of moduli. Applying the exclusion gives (3).
Independence at the primes of \(S\) implies that they are active,
since a rational local point would give a rational gradient relation.
Also \(P_p\) reduces to \(J(T_1(q))\) at each \(p\)-part of \(q\),
so \(v\) in (3) is an observation in the
[recurrence theorem](Dec30QCSurge.md) by the Chinese remainder
theorem. Use \(k=1000\) there and \(x=2^{(3k+120)b}\) at its
arbitrarily large good \(b\). Our range for \(q\) lies inside the
tested interval once \(b\) is large, and \(51/100<2k/(3k+120)\).
This contradicts (3), proving the consequence.

In particular, for local points agreeing away from one prime
\(\ell\), one can take every prime outside \(3n\ell\). The
[local criterion](Dec30QCLocal.md) supplies independent gradients
at all but at most two odd primes under nonrepresentation. Existence
of (1) on this cofinite set is the separate
[balanced minima input](Dec30LBBalance.md). The same deduction works
for disagreement at finitely many primes whenever (1) is available
after omitting all of them.

This conclusion concerns the local data. Distinct choices of
representatives of the same local data are allowed. It does not
supply a critical row or prove the existence of an integral
representation from a single row.
