# Two compatible cubic directions obstruct critical growth

This is a paper proof, including the auxiliary
[bounded-basis construction](Dec30BABases.md). It has no Lean
verification. It uses classical number field theorems and no measure
rigidity. The hypotheses are special. In particular it gives no
construction or exclusion of a general critical row.

Write \(F(X)=\sum_i X_i^3\), \(J(X)=(X_i^2)_i\), and let
\(n\in\mathbb Z\setminus\{0\}\). Suppose a single family of integral
columns \(T(q)\) has
\[
 T(q)\equiv T(m)\pmod{\gcd(q,m)},\qquad q^2\mid F(T(q))-n,
 \qquad \|T(q)\|\le Cq^{4/3}.                                 \tag{1}
\]
It suffices that all of (1) hold on the set of positive integers
supported on at most three distinct primes. The constant can be
arbitrary and a finite number of height exceptions can be absorbed
by increasing it. Let \(U_p=\lim_h T(p^h)\) in \(\mathbb Z_p^3\).

**Theorem.** There cannot be distinct primes \(s,r\), a cubic number
field \(K\) with one fixed \(\mathbb Q\)-basis \(b_1,b_2,b_3\), and
embeddings \(\sigma_p:K\to\mathbb Q_p\) for \(p=s,r\), such that
\[
                   J(U_p)\ \text{is proportional to}\
                   (\sigma_p b_i)_i\qquad(p=s,r).              \tag{2}
\]
The proportionality factors may differ. The requirement on the
basis matters. Merely knowing that the two gradients come from
cubic fields does not give (2).

For example, taking both local points from the same fixed cubic
branch of the [finite row theorem](Dec30QCKit.md), with its three
independent squared coordinates, supplies exactly (2). Thus a row
with that pair cannot meet (1) on every prime triple. In particular
no single row obtained by assigning each prime a point from a fixed
finite list of such branches can do so, by repetition of a branch.
The [40-row theorem](Dec30QCRay.md) allows the choice of row to
depend on the prime triple and is consistent with this obstruction.

There is also a **uniqueness consequence** with just one cubic
gradient. Suppose two families satisfying (1) agree on \(U_s\), with
the first condition in (2) at \(s\), and their gradient directions
coincide at all but finitely many primes inert in \(K\). Then their
local points agree at every prime. This concerns the local points,
as the choices of representatives need not be unique.

## Affine hypotheses and change of lattice

Take columns \(X_p\in\mathbb Z_p^3\) for all primes and primitive
rows \(P_p\in\mathbb Z_p^3\) at a set of primes \(S\). Let \(E\)
be a specified set of at most three primes. Call \(q\) allowed if
\(\#(E\cup\operatorname{supp}(q))\le3\). For each allowed \(q\)
assume there is an integral column \(Y(q)\) with
\[
 \|Y(q)\|\le Cq^{4/3},\qquad
 Y(q)-X_p\in p^h\mathbb Z_p^3,\qquad
 P_p(Y(q)-X_p)\in p^{2h}\mathbb Z_p\quad(p\in S),             \tag{3}
\]
where \(h=\operatorname{ord}_p q\) and the middle condition holds at
every prime. The last two conditions at \(p\in S\) are equivalent to
\[
 v(Y(q)-X_p)\in p^{2h}\mathbb Z_p
 \quad(v\in\mathbb Z_pP_p+p^h\mathbb Z_p^3).                  \tag{4}
\]

Condition (1) gives (3) with \(E=\varnothing\), \(S\) all primes,
\(X_p=3nU_p\), \(Y(q)=3nT(q)\). Indeed \(F(U_p)=n\), the ordinary
congruence follows by compatibility, and Taylor expansion gives
\(3J(U_p)(T(q)-U_p)\in p^{2h}\mathbb Z_p\). Take
\(P_p=p^{-2a}J(U_p)\) with \(a=\min_i\operatorname{ord}_p U_{p,i}\).
We have \(3a\le\operatorname{ord}_p n\), enough for this primitive
normalization after scaling by \(3n\).

For \(Q\) allowed and supported in \(S\) let \(B\) have rows a basis
of the lattice
\[
 L(Q)=\{v\in\mathbb Z^3:
  v\in\mathbb Z_pP_p+p^{\operatorname{ord}_p Q}\mathbb Z_p^3
                     \text{ for all }p\mid Q\}.
\]
By local indices \(|\det B|=Q^2\). Suppose \(Z\) is any integral
column satisfying the congruences in (3) at \(Q\), and
\(\|B\|\le C_1 Q^{2/3},\ \|Z\|\le C_1 Q^{4/3}\). Define
\[
 P'_p=P_p B^{-1}\ (p\in S),\qquad
 X'_p=Q^{-2}B(X_p-Z),\qquad
 Y'(q)=Q^{-2}B(Y(Qq)-Z).                                    \tag{5}
\]
Then (3) holds for the new data with \(E\) enlarged by
\(\operatorname{supp}(Q)\), with the same \(S\) and a constant
depending only on \(C,C_1\). In fact \(X'_p\) is integral locally
by (4). The column \(Y'(q)\) is integral at all primes by the same
argument, hence integral over \(\mathbb Z\). For \(p\in S\), writing
\(a=\operatorname{ord}_p Q\), \(k=\operatorname{ord}_p q\), the row
\(P'_p\) is primitive since \(P_p\) is primitive in the local lattice
with basis \(B\), and
\[
 (\mathbb Z_p P'_p+p^k\mathbb Z_p^3)B
                  =\mathbb Z_p P_p+p^{a+k}\mathbb Z_p^3 .
\]
Now apply (4) at \(Qq\). The remaining ordinary congruences and
the size bound follow directly. Any simultaneous \(p\)-adic limit of
such data with uniform constants and fixed \(E,S\) also satisfies
(3). For each fixed \(q\) there are only finitely many bounded integral
candidates and the congruence conditions are closed. Primitive rows
remain primitive under limits.

## Three observations at consecutive scales

Suppose (3) holds with \(E=\{s\}\), and for every \(k\ge k_0\),
\(N=2^k\), we have three independent integral rows \(w_i\) at powers
\(q_i=t_i^{h_i}\) of primes \(t_i\in S\setminus\{s\}\), all primes
used across these scales distinct, with each \(P_{t_i}\) lying in
a rational plane and
\[
 e^N\le q_i\le e^{1.01N},\qquad \|w_i\|\le e^{0.52N},\qquad
 w_i\in\mathbb Z_{t_i}P_{t_i}+q_i\mathbb Z_{t_i}^3.            \tag{6}
\]
Then the \(X_p\) are all one integral column \(H_*\). For \(k_0\)
sufficiently large in terms of \(C\), we have
\(\|H_*\|\le\exp(4\cdot 2^{k_0})\).

Indeed put \(b_i=w_iY(q_i)\). For any prime power \(p^a\le e^{N/20}\),
the modulus \(q_i p^a\) is allowed. By (4),
\[
                q_i^2\mid w_i(Y(q_i p^a)-Y(q_i)).
\]
The absolute value is at most
\(6C e^{0.52N}q_i^{4/3}e^{N/15}<q_i^2\) at large scales.
Thus \(b_i\equiv w_i X_p\bmod p^a\) by ordinary compatibility.
Solve the three equations \(w_i H=b_i\) over \(\mathbb Q\), writing
the result \(A_k/D_k\) by Cramer's rule. Since \(|b_i|\le e^{2N}\)
at large \(k\), we have
\[
 0<|D_k|\le e^{2N},\quad \|A_k\|\le e^{4N},\quad
 A_k-D_k X_p\in p^a\mathbb Z_p^3\qquad(p^a\le e^{N/20}).
\]
Consequently \(D_{k+1}A_k-D_k A_{k+1}\) is divisible by the
least common multiple up to \(\lfloor e^{N/20}\rfloor\).
This exceeds the size bound \(2e^{10N}\) for large \(k\). For
instance the lcm up to \(M\) is at least \(2^M/(M+1)\) since each
binomial coefficient in row \(M\) divides it, by the factorial
valuation formula. Thus the rational columns agree at consecutive
scales, giving a single rational \(H_*\) with the required real
bound. The determinant \(D_k\) could absorb all the tested precision
at a fixed prime, so we still need to identify \(H_*\) locally.

### A fixed-prime test

Suppose \(E\) contains at most two primes and \(t\in S\) is outside
\(E\). Let \(D_t=P_t\) lie in a rational plane \(V\). Suppose for some
fixed rational column \(H\) that
\[
       wY(t^h)=wH
   \quad\text{for all integral }w\in V\cap L(t^h)
   \text{ with }\|w\|\le C_2 t^{h/2}                          \tag{7}
\]
at all sufficiently large \(h\), for every fixed \(C_2\).
If \(D_t\) is a rational ray, let \(V_0\) be that ray, otherwise
let \(V_0=V\). Then
\[
                 V_0(X_p-H)=0
     \quad\text{for every }p\ne t
     \text{ with }\#(E\cup\{t,p\})\le3.                      \tag{8}
\]

For a rational ray simply use its fixed primitive integral generator
at every depth. For an irrational direction in the plane there are
arbitrarily large \(h\) for which \(V\cap L(t^h)\) has a basis of
lengths \(O(t^{h/2})\). To see this, the lattice \(V\cap\mathbb Z^3\)
is primitive and \(D_t\) is primitive in its local completion. Thus
the sublattice at depth \(h\) has index \(t^h\) and Euclidean
covolume \(c t^h\). If its first minimum were below
\(\eta t^{h/2}\) at all large depths, with \(\eta^2\sqrt t<c\),
consecutive shortest vectors would be parallel by the area bound
in the earlier lattice. A fixed rational ray different from \(D_t\)
meets these lattices only in multiples of \(t^{h-O(1)}\) of its
primitive vector, a contradiction. At the arbitrarily large depths
with first minimum at least \(\eta t^{h/2}\), the first minimum is
also \(O(t^{h/2})\) by pigeonholing in a fixed plane basis. Extend
a shortest vector to a basis and reduce the second vector along
the first. The perpendicular component is the covolume divided by
the first length, yielding the required bound.

For a fixed \(p^a\) as in (8), comparison at \(t^h p^a\) as above
gives \(wY(t^h p^a)=wY(t^h)\) for all such basis vectors at large
depths, since \(1/2+4/3<2\). By (7), \(w(X_p-H)\in p^a\mathbb Z_p\).
In the plane case the determinant of that basis in the fixed
integral plane lattice is \(\pm t^h\), a unit at \(p\). Hence every
fixed integral vector of \(V_0\) gives the congruence for every \(a\).
This proves (8).

### Recovering all local columns

Return to the hypotheses of (6). Fix any one of the primes \(t\)
used there. We verify (7) with \(H=H_*\). For large \(h\) choose
\(N=2^k\le h\log t<2N\). As before, for any
\(w\in L(t^h)\) of norm at most \(C_2 t^{h/2}\),
\[
               wY(t^h)\equiv w X_p\pmod{p^a}
                      \qquad(p^a\le e^{N/20}).
\]
Indeed \(t^{h/2}(t^h e^{N/20})^{4/3}=o(t^{2h})\).
Thus \(w A_k-D_k wY(t^h)\) is divisible by the same lcm and has
size \(O_{C,C_2}(e^{8N})\), forcing it to vanish. This proves (7)
without division in any local ring.

Fix a prime \(p\). For all the chosen \(t\ne p\), (8) holds. The
subspaces \(V_0\) from those primes together span \(\mathbb Q^3\).
Otherwise a single nonzero integral column \(c\) would annihilate
all of them. Then in every sufficiently late triple of (6) we would
have \(q_i\mid w_i c\) for all three rows. Since the \(c\) is fixed,
the size bound would give \(w_i c=0\), contradicting independence.
Hence \(X_p=H_*\). This holds at every prime, so \(H_*\) is integral.
The asserted bound follows by using the first scale. All thresholds
in the bound on \(\|H_*\|\) depend only on the size constant in (3).

## A rational value at a cubic direction

Assume (3) for \(E=\varnothing\), with \(s\in S\) and \(P_s\) the
cubic direction in (2). Suppose \(S\) includes all but finitely many
primes inert in \(K\). If \(X_s\) is rational, all \(X_p\) are the same
integral column. Indeed multiply all columns by a common denominator
so that \(X_s\in\mathbb Z^3\). Use the sequence (2) of
[the basis construction](Dec30BABases.md), with \(\zeta\) chosen for
its simultaneous observations (6) at shift zero. Apply (5) with
\[
                Q=Q(m_\nu),\quad B=B(m_\nu),\quad Z=X_s.
\]
This \(Z\) satisfies the base congruences. By the uniform basis bound
we may take a limit of (5) satisfying (3) with \(E=\{s\}\). The
directions at the chosen auxiliary primes lie in rational planes by
(4) of the basis construction and have the observations (6) above.
The limit therefore has one integral column, which is zero because
the transformed \(s\)-component is zero. For each \(p\ne s\) the
matrices \(Q^{-2}B\) are integral automorphisms over \(\mathbb Z_p\).
Thus \(Q^{-2}B(X_p-X_s)\) can tend to zero only if \(X_p=X_s\).
After undoing the scaling, the original common rational column belongs
to \(\mathbb Z_p^3\) at every prime, hence is integral.

For two rows as in the uniqueness consequence, subtract the scaled
columns \(3nT(q)\) and local points \(3nU_p\) from the two systems.
The difference satisfies (3) with \(S\) the primes where the gradient
directions agree, since primitive representatives of one direction
differ by a local unit. Its value at \(s\) is zero. The last paragraph
proves the claimed uniqueness.

## Small representatives along the cubic axis

Continue to assume (3) with \(E=\varnothing\) and \(s,S,K\) as in
the last section, now with arbitrary \(X_s\). Use the notation
\(A,H,h_0,Q(m),B(m),a(m)\) of the basis construction. We show that
there are \(m_\nu\) with \(n_\nu\to\infty\), \(\|A m_\nu\|\le1\),
and integral columns \(Z_\nu\) satisfying the base congruences at
\(Q_\nu=Q(m_\nu)\) such that
\[
 \frac{\|Z_\nu\|}{Q_\nu^{4/3}}\to0,\qquad
 Q_\nu^{-2}B(m_\nu)(X_p-Z_\nu)\longrightarrow0
                    \quad\text{at every fixed }p.             \tag{9}
\]

Choose \(u_0=0\), and for \(l\ge1\) choose exponents \(u_l\) with
first coordinate \(n(l)=4^l\) and \(\|A u_l\|\) uniformly bounded,
using unit reduction. Choose one sequence \(m_\nu\) as in (2) of
the basis construction with simultaneous observations for **all**
these shifts. For a fixed \(l\), write \(m=m_\nu-u_l\), eventually
with nonnegative first coordinate. At each such \(m\) apply (5)
with \(Q=Q(m),B=B(m),Z=Y(Q)\). Record also the real column
\[
                       x(m)=Q(m)^{-2}B(m)Y(Q(m)).
\]
By (1) of the basis construction the constants in (5) and the bound
on \(x(m)\) are uniform in \(l,\nu\). Pass to a diagonal subsequence
on which the real columns and transformed local data converge for
every fixed \(l\) and prime. Write \(x_l\) for the real limits.

At shift \(l\) the limiting directions have (6) for every
\(k\ge\max(k_*,l)\) with fixed sufficiently large \(k_*\). Thus by
the preceding argument the transformed local columns have the same
integral limit \(H_l\) at every prime, with
\[
                \|H_l\|\le\exp(4\cdot 2^{\max(k_*,l)}).
\]
For a fixed shift put
\[
                M_l=s^{2Hn(l)} B_0 D(a(u_l))^{-1} B_0^{-1},
                  \qquad n(0)=0 .
\]
The linear map \(Q(m_\nu-u_l)^{-2}B(m_\nu-u_l)\) is \(M_l\)
times \(Q(m_\nu)^{-2}B(m_\nu)\). Moreover
\[
           x(m_\nu-u_l)-M_l x(m_\nu)\in\mathbb Z^3 .
\]
Indeed this difference is the earlier normalized basis map applied
to \(Y(Q(m_\nu-u_l))-Y(Q(m_\nu))\), integral by (4) at the earlier
modulus. Since it converges in the reals it is eventually constant.
The difference of the corresponding transformed local columns is
its negative at every prime, by (5). Taking limits and using that
the \(H_l\) are rational gives an equality in the real space
\[
                       x_l+H_l=M_l(x_0+H_0).
\]
By (1) of the basis construction,
\(\|M_l^{-1}\|\ll s^{-4H n(l)/3}\). This tends to zero fast enough
to dominate the displayed bound on \(H_l\). It follows that
\(x_0+H_0=0\).

Now put \(Z_\nu=Y(Q_\nu)+Q_\nu^2 B(m_\nu)^{-1}H_0\). The added
column is integral by the determinant and preserves the base
congruences by (4). The transformed local columns tend to zero.
Also \(Q_\nu^{-2} B(m_\nu)Z_\nu\to0\) in the reals, giving the
first assertion of (9) by the inverse bound in (1) of the basis
construction. This proves (9).

## Exposing a single nonzero local difference

Suppose now \(X_s\notin\mathbb Z^3\) and there is the second prime
\(r\in S\) of (2), with the same field and basis. For the rest of
the proof take \(S\) to be all primes, as provided by (1). Denote
the local columns in (9) by \(y_{\nu,p}\). In particular
\(y_{\nu,s}\ne0\) and \(y_{\nu,s}\to0\).

For \(k\ge0\) choose \(v_k\) with first coordinate \(k\),
\(\|A v_k\|\) bounded, \(v_0=0\). The successive differences
\(v_{k+1}-v_k\) range over a finite set, since their unit logarithms
are bounded. Put
\[
          R_k=s^{-2Hk} B_0 D(a(v_k)) B_0^{-1}.
\]
Replacing \(m_\nu\) by \(m_\nu+v_k\) with \(Z_\nu\) unchanged in
(5) gives local columns \(R_k y_{\nu,p}\). For \(p\ne s\),
\(R_k\) is an integral automorphism. At \(s\), for every fixed
nonzero \(y\), \(\|R_k y\|_s\to\infty\). In the field factors on
columns before conjugation by \(B_0\), the multiplier has valuation
\(-2Hk\) at the distinguished place and is \(s^{-Hk}\) times a
unit on the complement. Multiplication by local units and their
inverses is uniformly bounded in fixed coordinates.

For each \(\nu\) take \(k_\nu\) just before the first exit of
\(R_k y_{\nu,s}\) from \(\mathbb Z_s^3\). The vectors at \(k_\nu\)
are integral and have norms bounded below by a fixed positive
constant, since \(R_{k+1}R_k^{-1}\) ranges over a finite set.
Also \(k_\nu\to\infty\) by (9). At this enlarged modulus the same
\(Z_\nu\) still satisfies the base congruences, precisely because
the new local columns are integral, by (4) and the basis property.
Its size bound persists and the normalized bases remain bounded.
Take a limit of (5) at the enlarged moduli. This gives (3) with
\(E=\{s\}\) and
\[
                   X_s'=u\ne0,\qquad X_p'=0\quad(p\ne s).
                                                               \tag{10}
\]
The transformed direction at \(r\) is the fixed projective row
\(P_r B_0^{-1}\), because \(P_r\) is an eigenrow for the action of
every \(a\in K\). This is still a cubic direction, with a new
rational basis of the same field.

## Eliminating (10)

Apply the basis construction again, now at \(r\) for this new cubic
direction. Use tildes for the resulting number field data, so
\(\widetilde Q(m)=r^{\widetilde h_0+\widetilde H n}\).
At such a base we may take \(Z=0\) in (5) by (10). The transformed
local column at \(s\) is
\(\widetilde Q(m)^{-2}\widetilde B(m)u\). We arrange in (2) of
the basis construction that this tends to
\[
                  u_*=r^{-2\widetilde h_0}\widetilde B_0 u\ne0 .
\]
It suffices to set \(\zeta_p=0\) at a fixed finite set of primes
including \(s\). Indeed the matrices for all generators and the
scalar \(r\) are units at \(s\). The orders of their reductions
modulo \(s^j\) divide their orders modulo \(s\) times powers of \(s\),
by the successive congruence kernels. Include all prime divisors of
the orders modulo \(s\) in the prescribed set.

Choose a primitive integral column \(c\) annihilated by all rational
rows \(w\) with \(wu_*=0\). Such a column exists since this rational
subspace has dimension at most two. At a sufficiently large inert
\(t\) off the prescribed set, use (4) of the basis construction with
shift zero and this \(c\). Prescribe the components at primes
dividing \(t^3-1\) to be zero and choose \(\zeta_t\) as there. Thus
in the limit at \(r\) we obtain (3) with \(E=\{s,r\}\), a nonzero
column \(u_*\) at \(s\), zero at every other prime, and a direction
at \(t\) lying in a rational plane but outside \(wc=0\).

At every \(t^h\) take \(Y(t^h)=0\), which is allowed since the
local column there is zero. The fixed-prime test (7) applies with
\(H=0\), and (8) at \(p=s\) gives \(V_0 u_*=0\). This forces
\(V_0\) into \(wc=0\) by the choice of \(c\), contradicting the
direction at \(t\). The largest prime support used here is
\(\{s,r,t\}\), since \(s\) was already in \(E\).

Thus (2) in the affine setting forces \(X_s\in\mathbb Z^3\), and
then all \(X_p\) are one integral column by the rational-value
argument. For (1), even rationality of \(3nU_s\) is impossible
under (2), since a nonzero rational triple of squares cannot be
proportional to three independent basis elements. This proves the
theorem.
