# Completing the prime-power determinant transform

Retain \(D,F,A,M,L\) from [Witt](Dec29FXWitt.md),
\(s,e,C,V,l,\rho,N_d\) from [Pencil](Dec29FXPencil.md), and
the regular cyclic classes \(\mathcal E_k\) of
[Local Transfer](Dec29FXLocalTransfer.md).
Write \(q=p^k,\ R_k=\mathbb Z/q\mathbb Z\) and take
\(\psi_k\) a primitive additive character of \(R_k\). Set
\[
             S_k(U)=\sum_{x\in R_k^3}\psi_k(D(x,U)).
\]
This note handles the remaining prime powers for this transform,
including the extra term when \(p>3\) splits and the centered
translation is primitive with \(p\mid C\). The additional term is a
one-variable cubic sum. The case \(p=2\) also gives an elementary
closed evaluation. Together with [Wild](Dec29FXWild.md), these
calculations apply at every finite place, for **complete** sums.

## Reductions and formula

For \(p\ne3\) center \(U\) by subtracting \(t{\bf1}\), \(t=s(U)/3\).
If \(W=U-t{\bf1}\) then \(S_k(U)=\psi_k(t^3+t e(W))S_k(W)\).
Thus take \(s(U)=0\) and put \(f(Z)=Z^3+e(U)Z\).
For \(U=pU_1,\ k\ge2\), all contributing \(x\) are zero modulo \(p\),
since the gradient of \(F\bmod p\) vanishes only there.
Scaling gives \(S_k=p^{3k-3}\) at \(k=2,3\),
and \(S_k=p^6 S_{k-3}(U_1)\) for \(k>3\), with the reduced
character \(\psi_k(p^3\,\cdot)\).
At \(k=1\) use the finite-field formula of [Pencil](Dec29FXPencil.md)
for \(p>3\). For \(p=2\) the centered answer is zero if
\(U\equiv0\bmod2\) and four otherwise. This follows by the eight
evaluations at each of \(0,(0,1,1),(1,0,1),(1,1,0)\), giving
respectively four, six, six and six zeros.

For **primitive** centered \(U\) and \(k\ge2\) the answer is
\[
 \boxed{\quad
 S_k(U)=q\sum_{[\xi]\in\mathcal E_k}\psi_k(N_{d(\xi)}(U))
       +3q\,{\bf1}_{p\mid C}\sum_{r\in R_k}\psi_k(f(r)).
 \quad}                                                            \tag{1}
\]
At \(p>3,\ p\nmid C\) this was proved in [Local Transfer](Dec29FXLocalTransfer.md).
For \(p\ne3\) we have \(C=-3e(U)\), and a primitive vector with
\(p\mid C\) gives a nonzero isotropic direction of the centered plane.
Thus this case requires \(p\equiv1\bmod3\).

## The three triple-root charts

Let \(p>3\) and \(p\mid C\), with \(U\) centered primitive.
Work first on \(D\equiv0\bmod p\), the triple-root residue.
No regular class on the right of (1) gives this residue. Otherwise
the three linear forms of the orthonormal frame would all vanish
modulo \(p\) since their three symmetric functions vanish.

We show that **only rank one** can contribute on the left.
In the residue field put \(T=A(x,U,0)\) on this level.
It has characteristic polynomial \(Z^3\), hence \(T^3=0\).
Stationarity in \(x\) implies \(T^2=T^\#\in L\) by determinant
differentiation. Write \(T^2=A(y,W,0)\).
By trace and the trace pairing, \(W\) has sum zero and
\(U\cdot W=\operatorname{tr}(T^3)=0\).
Since the centered plane is nondegenerate and \(U\) is nonzero
isotropic, \(W=hU\). The following fact will also give the
Jacobian for the charts.
\[
       B\in M(\mathbb F_p^3),\quad B^2\in L
                  \quad\Longrightarrow\quad B=0.                   \tag{2}
\]
Indeed \(\operatorname{tr}(M(z)^2M(y))=3\sum z_i^2 y_i\).
If \(h=0\), apply (2) to \(B=T^2\) to conclude \(T^2=0\).
If \(h\ne0\) apply it to \(B=T-T^2/h\), whose square is \(T^2\).
The conclusion \(T=T^2/h\) forces \(T=0\), excluded by \(U\ne0\).
Thus \(T^2=0\), and the rank is one.

There are exactly three such points. Indeed the rank-one
parametrization of [Pencil](Dec29FXPencil.md) above the direction
\([V]=[U]\) has three distinct residue points. Its direction is
exceptional, so one can take \(d=(1,\omega,\omega^2)\) or its reverse
with a primitive cube root \(\omega\). The fiber is \(r^3+1=0\).
The scalar multiplying \(R(\xi)\) is fixed by \(U\).

For each point conjugate the residue matrix to \(e_{13}\),
lifting the basis change integrally. In this basis write
\[
 T=\begin{pmatrix}x'&y&c\\ d&e'&f'\\ g&h&l'\end{pmatrix},\qquad
 r=e'-f'y/c,\qquad z=d-f'(x'-r)/c,\qquad b=ch-y(l'-r).
\]
The entry \(c\) is a unit. A Schur complement at this entry gives
\[
                  D(x,U)= f(r)+zb .                                \tag{3}
\]
In fact \(\det(T-rI)=zb\), with \(T\) now the variable matrix.

The initial linear parts of \(r,z,b\) are the entries \(22,21,32\).
To see independence on the conjugate of the three-dimensional
space \(M(x)\), suppose \(B\) in that space has all three entries
zero. The \(31\) entry is zero by orthogonality to \(e_{13}\),
since the residue point belongs to the conjugated \(L\).
Now \(B\) is upper triangular with middle diagonal entry zero.
As \(\operatorname{tr} B=\operatorname{tr} B^2=0\), all diagonal
entries vanish. Thus \(B^2\) is a multiple of \(e_{13}\),
and (2) applied in the conjugated coordinates gives \(B=0\).
The derivative is invertible, proving by digit lifting that the
chart parametrizes \((pR_k)^3\) bijectively.

For \(k\ge2\), the sum of \(\psi_k(zb)\) on \((pR_k)^2\)
is \(q\), by summation in \(b\). And in the cubic sum only
\(r\equiv0\bmod p\) contributes since \(f'(r)\equiv3r^2\bmod p\),
where here the prime denotes differentiation. This proves
the second term of (1) on multiplying by three.

## The other residues at a split prime

On \(D\equiv n_0\ne0\bmod p\) all characteristic roots are simple.
The proof of (1) of [Local Transfer](Dec29FXLocalTransfer.md) applies
to every regular center. In particular, the two directions of the
eigenline incidence equation there have nonzero discriminant, so any
stationary points for an irreducible residue polynomial at regular
centers are the same nondegenerate double-fiber points as in that proof.

Here are details for the new exceptional centers. Work over the
splitting field of the residue polynomial if necessary and fix one
root \(\lambda\). The center equation
\[
                       V\cdot U-\lambda l=0
\]
has precisely one exceptional direction, \([V]=[U]\).
The first term vanishes to order two in this direction because
the tangent line at \([U]\) to the conic \(e(V)=0\) is
\(V\cdot U=0\). The term \(l\) has a simple zero, and
\(\lambda\ne0\). The fiber map on the curve \(E\) is unramified
at the three points there, by the simple roots of \(r^3+1=0\).
Consequently in the incidence chart \(z x'+g(y,z,\lambda)=0\)
the derivative in the curve variable \(y\) is a unit.
One may use \(\lambda\) itself as a free local coordinate
by solving for \(y\), so \(D=f(\lambda)\) has nonzero derivative.
This excludes a stationary disk already over the residue field.

In the irreducible case the remaining regular direction is
Frobenius-cyclic by the argument for (2) of [Pencil](Dec29FXPencil.md).
There is at most one double point above it. If present the node and
the associated cyclic class are rational by uniqueness, and their
quadratic contributions compare over the odd cubic extension exactly
as in [Local Transfer](Dec29FXLocalTransfer.md). This proves (1)
also on every nonzero residue.

## Two

The eigenline chart at a simple root used in
[Local Transfer](Dec29FXLocalTransfer.md) needs only smoothness of
\(E\) and its kernel-plane image and the unit coefficient \(l\).
Both curves are smooth at two by the same rank and derivative
argument as in [Pencil](Dec29FXPencil.md), using \(3\ne0\) and the
coordinate determinant \(729\ne0\). The conic parametrization and
the first two symmetric functions also remain valid, directly by the
coordinate identities. The centered primitive \(U\) has two odd
entries and one even entry, with \(e(U)\) odd.

At \(D\equiv1\bmod2\) the characteristic polynomial \(Z^3+Z+1\)
is irreducible. Over the splitting field no exceptional direction
can occur since \(C\) is a unit. The binary quadratic center equation
has nonzero middle coefficient \(\lambda\) and hence distinct roots.
The fiber \(r^3-ab(a+b)=0\) over such a direction is simple as well.
Otherwise \(ab(a+b)=0\), making the direction rational and forcing
\(\lambda\) rational. Thus there is no stationary point either in
the incidence chart or on the cyclic cover, and both sums vanish.

At \(D\equiv0\bmod2\) use the simple root zero. The chart proof
applies even though the other root is repeated. Indeed the
coefficient of \(\lambda\) is a unit at each center, and after solving
for \(\lambda\) only the hyperbolic sum is used. This gives (1)
without any use of quadratic Gauss sums at two.

### Evaluation in one variable

For clarity, (1) at two can be evaluated using one dyadic quadratic
sum. Cyclically reorder \(U=(u,v,w)\) to have \(u\) even, which
preserves the frame product. Put \(a=v-w,\ B=v-u,\ \delta=v_2(a)\),
allowing \(\delta=\infty\), and define
\[
        L(z)=\frac{u+(u+v-w)z+v z^2}{1+z+z^2},\qquad N(z)=f(L(z)).
\]
Let \(\psi_k(y)=\exp(2\pi i A y/2^k)\) for odd \(A\).
Only the following one-dimensional integral is needed, with
probability Haar measure:
\[
                   \frac{2 S_k(U)}{q^2}
                    =\int_{\mathbb Z_2}\psi_k(N(4T))\,dT .            \tag{4}
\]
Indeed the rational representative selected by the root zero reduces
to \(d=(1,-1,0)\) and the sole residue point of the fiber.
Write \(d=(1,-1-z,z)\). Its root parameter \(r\) satisfies
\[
               (1-2r)z(1+z)=r(r^2+2).
\]
Taking \(r=2h\) gives \(z=4T\) with
\(T(1+4T)=h(1+2h^2)/(1-4h)\).
Both sides define bijections in their variables modulo every power
of two, by simple reduction and lifting. The weight of the root
residue is \(1/2\) and its frame coordinate is \(L(z)\), giving (4).

For \(\delta=1\), (4) equals \(\psi_k(N(0))\) for \(k\le3\)
and zero thereafter. For \(\delta=2\), it equals \(\psi_k(N(0))\)
for \(k\le5\) and zero thereafter. To check both statements use
\[
        L(4T)-u=\frac{4aT+16BT^2}{1+4T+16T^2}.
\]
Since \(f'(u)\) is odd, the change in \(N\) divided by 8 for
\(\delta=1\) reduces as a polynomial to \(T\bmod2\).
For \(\delta=2\) divide by 16, obtaining \(T+T^2\bmod2\).
The latter vanishes as a function modulo two but its derivative
is a unit. These facts give the stated cutoffs by translation.

For \(\delta\ge3\), let \(T_*\) be the unique dyadic root of
\[
                   a/8+B T+2(w-u)T^2=0.
\]
Set \(z_*=4T_*,\ \lambda=L(z_*)\) and
\(\eta=(v-\lambda)f'(\lambda)/(1+z_*+z_*^2)\), an odd unit.
For \(k\le4\), (4) equals \(\psi_k(f(\lambda))\).
For \(k\ge5\) its value is
\[
 \psi_k(f(\lambda))\,2^{4-k}
    \sum_{t\bmod 2^{k-4}}
        \exp\left(2\pi i A(\eta+4{\bf1}_{k=7})t^2/2^{k-4}\right).
                                                                    \tag{5}
\]
In fact \(L'(z_*)=0\) by the defining equation, so exactly
\(L(z)-\lambda=(v-\lambda)(z-z_*)^2/(1+z+z^2)\).
At \(T=T_*+t\) the change in \(N\) divided by 16 is thus
\(\eta t^2+4t^3 H(t)\), where \(H\) is integral analytic
and reduces to the constant one modulo two. This follows by
expanding the denominator, whose linear increment in \(t\)
is \(4(1+2z_*)t\), and using the cubic Taylor expansion of \(f\).
At exponents one and two only \(\eta t^2\) remains. At exponent
three use \(4t^3\equiv4t^2\bmod8\). At any exponent \(l\ge4\)
the odd \(t\)'s cancel by translation by \(2^{l-2}\), since the
derivative has valuation one there. Substituting \(t=2s\) and
dividing by four leaves \(\eta s^2+8s^3 H(2s)\). The perturbation
is now zero modulo eight and increases in divisibility on every
further step. The ordinary quadratic sum obeys the same reduction,
giving (5).

## Checks

[Dec29FXSplit.lean](Dec29FXSplit.lean) verifies the Schur identity,
(2), the nilpotent modification, the corner calculation for independence,
and the algebraic identities for the dyadic fiber and the critical
coordinate. The remaining chart, stationary and character-sum arguments
are paper proofs. The triple-root term was tested directly at
\(7^2,7^3,13^2\) on \(U=(1,v,-1-v)\) with \(v\) a lifted primitive
cube root of unity and with \(v\) decreased by \(p\).
The dyadic evaluation was checked through \(2^7\) on
\(U=(-v-w,v,w)\) for
\((v,w)=(1,3),(1,5),(1,7),(1,9),(1,17),(1,1),(3,-5)\).
