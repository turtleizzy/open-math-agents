# Prime coincidences alone can force an integer point

This paper argument improves the range of the
[finite precision test](Dec30QCPatch.md). One can replace the
conditions at every modulus up to a cutoff by conditions on a subset
of the primes, and permit a center of exponential height.

Write \(F(X)=\sum X_i^3,\ J(X)=(X_i^2)_i\), using maximum norms.
Suppose \(n\) is a noncube integer and \(T\) is a compatible row with
\[
 F(T(q))\equiv n\pmod {q^2},\qquad
 d\mid q\ \Rightarrow\ T(q)\equiv T(d)\pmod d,\qquad
                       \|T(q)\|\ll q^{4/3}.
\]

**Theorem.** Fix \(\epsilon>0\). For all sufficiently large \(X\),
let \(\mathcal P\) be any set of at least \(X^{2/3+\epsilon}\)
primes up to \(X\). Let \(A\in\mathbb Z^3,\ 0\ne D\in\mathbb Z\).
If
\[
     \max(\|A\|,|D|)^{1000}\le\prod_{p\in\mathcal P}p,\qquad
                  A\equiv D T(p)\bmod p
                         \quad(p\in\mathcal P),                 \tag{1}
\]
then \(A/D\) is an integer triple of level \(n\).
The threshold for \(X\) is uniform in \(A,D,\mathcal P\).

In particular for a noncube without a representation and
\(0<\alpha<1\), a center of height at most \(2^{X^\alpha}\) agrees
with the row at no more than \(X^{\max(2/3,\alpha)+o(1)}\) primes up to
\(X\). Conversely a constant row from an integer solution meets
(1) for every fixed \(0<\epsilon<1/3\) and sufficiently large \(X\).
Thus existence of a row with (1) for arbitrarily large \(X\) is a
representation criterion. It does not supply the row.

## Two sets of products

We may take \(0<\epsilon\le1/4\). Put \(\delta=\epsilon/1000\).
Write \(R\) for the original height \(\max(\|A\|,|D|)\).
Cancel the common gcd of the center and discard primes dividing the
original denominator. Write \(M\) for the product of remaining
primes. Then
\[
              M\ge R^{999},\qquad
         \log M\ge(999/1000)\log\left(\prod_{p\in\mathcal P}p\right).
\]
So at least \(X^{2/3+\epsilon}/(2\log X)\) primes remain for large
\(X\), taking natural logarithms and using \(\log 2>0.6\).
All satisfy the reduced congruence as well. Continue to denote the
reduced pair by \(A,D\).

Reserve the larger half of the remaining primes for a product \(M_0\).
Thus \(M_0\ge\sqrt M\). By dyadic subdivision some interval
\((H/2,H]\subset(0,X]\) contains at least
\(H^{2/3+3\epsilon/4}\) of the unreserved primes, with
\(H\ge X^{1/2}\) for large \(X\).

Choose a fixed integer \(k\ge1000/\delta\) and put \(Y=H^k\).
Thus \(X\le Y^{\delta/100}\), and \(M\) exceeds every fixed power
of \(Y\). Split the unreserved primes in this interval into two
parts as equally as possible and form sets \(\mathcal M\) and
\(\mathcal N\) consisting of products of \(k\) distinct primes
from the first and second parts respectively. By unique factorization
both sizes are at least \(Y^{2/3+\epsilon/2}\) for large \(Y\).
Each product lies between \(2^{-k}Y\) and \(Y\).

**Multiplier lemma.** For any \(x\in\mathbb R\), there is a pair
of positive integers \(r,g\) with \(g\mid r\), and an integer \(a\),
satisfying one of the following.
\[
\begin{array}{rll}
\text{I.}&g=1,\quad r\le Y^{2/3-42\delta},&
                          |rx-a|\le 2Y^{-4/3-6\delta},\\
\text{II.}&r=g=uv,\quad u\in\mathcal M,\quad v\in\mathcal N,&
                          |rx-a|\le Y^{-3\delta}.
\end{array}                                                      \tag{2}
\]
In particular \(g\) is squarefree and supported on \(\mathcal P\).

For \(1\le h\le J=\lfloor Y^{8\delta}\rfloor\), Dirichlet
approximation gives coprime \(c,d\) with
\(1\le d\le Y^{4/3+6\delta}\) and
\(|dhx-c|\le 2Y^{-4/3-6\delta}\).
If \(d\le Y^{2/3-50\delta}\), take \(r=dh\) in case I.
Otherwise write \(\alpha=hx\), \(e(t)=\exp(2\pi i t)\).
Cauchy–Schwarz in the first factor and a geometric sum give
\[
 \left|\sum_{u\in\mathcal M,\,v\in\mathcal N}e(\alpha uv)\right|^2
  \ll |\mathcal M|\,|\mathcal N|
    \left(Y+\sum_{1\le l\le Y}
         \min(Y,\|l\alpha\|_{\mathbb R/\mathbb Z}^{-1})\right).
\]
Indeed extend the outer sum of squares to all \(1\le u\le Y\).
Each nonzero difference of the two remaining factors occurs at most
\(|\mathcal N|\) times. In any block of \(\lfloor d/4\rfloor\)
consecutive integers the phases \(l\alpha\) are separated by at
least \(1/(2d)\) on the circle since \(|\alpha-c/d|\le2/d^2\).
Thus the parentheses are
\[
             \ll (1+Y/d)(Y+d\log d)
             \ll Y^{4/3+50\delta}\log Y .
\]
After dividing the original sum by \(|\mathcal M|\,|\mathcal N|\)
this is a bound \(O(Y^{-\epsilon/3})\), uniformly in \(h\).

If case I never held, the average over the product set of
\[
             K_J(uvx)=\frac1J
                  \left|\sum_{j=0}^{J-1} e(juvx)\right|^2
\]
is therefore \(1+O(JY^{-\epsilon/3})=1+o(1)\), by expansion.
At circle distance greater than \(Y^{-3\delta}\) the kernel is
\(O(Y^{6\delta}/J)=o(1)\). This forces case II.

## Projection at a putative denominator prime

The congruences imply \(M\mid F(A)-nD^3\), hence \(F(A)=nD^3\)
by size. If \(|D|>1\) take a prime \(\ell\mid D\) and let \(Q\)
be the least power of \(\ell\) at least \(R^{100}Y^{10}\). Then
\[
        R^{100}Y^{10}\le Q\le R^{101}Y^{10},\qquad B=Q^2 .
\]
Set \(U=T(MB)\). Taylor expansion at \(A\), using
\(M\mid A-DU\), gives \(M^2\mid 3(A-DU)\cdot J(A)\).
The absolute value on the right is
\[
           \ll R^3(MQ^2)^{4/3}\ll M^{4/3}R^{273}Y^{27}=o(M^2).
\]
Thus \(U\) lies exactly on the tangent plane at \(A/D\)
and \(F(U)\equiv n\bmod B^2\).

Permute coordinates so \(L=|A_0|=\|A\|>0\), and write
\(\Delta_i(v)=L^2v_i-A_i^2v_0\).
Apply the [projected vector lemma](Dec30QCPatchProject.lean)
at \(B\) to obtain
\[
 v\equiv cJ(U)\pmod B,\qquad
            0<\max_i|\Delta_i(v)|\le10n^2 LQ.                \tag{3}
\]
Its hypotheses in [Pole](Dec30QCPatchPole.lean) follow from the
reduction of \(A,D\), the level and the plane relation just proved,
and \(L\le Q\).

## Matching the observation

Take a largest divisor \(G_0\mid M_0\) with
\(G_0 Y^{2+\delta}\le L^3Q\). This exists. Also
\(M_0\ge\sqrt M\) exceeds \(L^3Q\le R^{104}Y^{10}\).
Thus some prime of \(M_0\) is left over, and each is at most \(X\).
Consequently
\[
             Y^{2+\delta}\le Z=L^3Q/G_0\le Y^{2+1.01\delta}.
\]
Apply (2) to \(x=G_0v_0/(BL^2)\). Set
\[
                 q=BG_0g,\qquad w=rG_0v-aB J(A).
\]
Then \(w\ne0\) by (3) and \(\Delta_i(w)=rG_0\Delta_i(v)\).
As \(G_0g\mid M\) we have \(T(q)\equiv U\bmod B\). Modulo
\(G_0g\) we have \(A\equiv DT(q)\) by the supplied primes,
and \(G_0g\mid rG_0\). By CRT, \(w\) is a scalar multiple of
\(J(T(q))\) modulo \(q\).

The factor \(L\) in (3) and the normalization by \(G_0\) cancel
all occurrences of \(L\) in the estimate
\[
 \frac{\|w\|^3}{q^2}
   \ll_n \frac{Z^2|rx-a|^3}{g^2}
                    +\frac{r^3}{Zg^2}
   \ll_{n,k}Y^{-\delta}.                                        \tag{4}
\]
Indeed \(|w_0|=BL^2|rx-a|\), and the other entries are at most
\(|w_0|+10n^2rG_0Q/L\). In case I the first term is
\(O(Y^{(2.02-18)\delta})\), and the second at most \(Y^{-127\delta}\).
In case II use \(2^{-2k}Y^2\le g=r\le Y^2\). The first term is
\(O_k(Y^{(2.02-9)\delta})\), and the second at most \(Y^{-\delta}\).

For each \(p\mid M\), Taylor expansion gives
\[
                  q^2\mid 3w\cdot(T(qp)-T(q)).
\]
By (4) and \(p^4\le X^4\le Y^{0.04\delta}\), the dot product
vanishes. This includes \(p\mid G_0g\). Hence
\(p\mid w\cdot(A-DT(q))\) for every supplied prime dividing \(M\).
Because \(q\le L^3Q^3\le R^{306}Y^{30}\), the absolute value of the
latter integer is \(\ll Rq^2\ll R^{613}Y^{60}=o(M)\). Divisibility by
\(M\) makes it zero. In particular \(B\mid w\cdot(A-DU)\).

Finally write \(w\equiv bJ(U)\bmod B\). Choose \(i\) with
\(\ell\nmid A_i\), which exists by reduction. The
[fifth-power identity](Dec29BlockEliminate.lean), applied as in
[Patch](Dec30QCPatch.md), gives
\[
     B\mid b C_i(A_i-DU_i)^5,\qquad
     C_i=F(A)(F(A)-A_{i+1}^3)(F(A)-A_{i+2}^3).
\]
Here \(C_i\ne0\) since \(n\) is a noncube. The last factor is a
unit at \(\ell\), so \(B\mid b C_i\). Therefore
\(B\mid C_i\Delta_j(w)=C_i rG_0\Delta_j(v)\) for every \(j\).
Cancel \(G_0\), coprime to \(B\). Choose a nonzero entry from (3).
Its absolute value after multiplication is
\[
                  |C_i r\Delta_j(v)|
                    \ll_n R^{10}Y^2Q=o(B),
\]
a contradiction. This excludes every denominator prime and proves
the theorem.

## Consequence for affine rank

Suppose now that \(n\) has no representation. Given \(a>0\), there
is a fixed \(K_a\) with the following property for all sufficiently
large real \(t\). Take all observations
\[
        0\ne v\equiv xJ(T(q))\bmod q,\qquad
        q\le2^t,\qquad q^2/\|v\|^3\ge K_a t^4 .
\]
The augmented vectors \((v,v\cdot T(q))\) together have rank at
most two. If two normals are independent, the line of intersection
of the associated affine planes contains **no rational tangent
point** \(P/E\) of \(F=n\) of height at most \(2^{at}\).

To see this, put \(X=C_a t\) for a sufficiently large constant.
By Taylor expansion and the height bound all observations satisfy
\[
               v\cdot T(p)\equiv v\cdot T(q)\pmod p
                         \qquad(p\le X)
\]
as soon as \(K_a\) is sufficiently large compared with \(C_a^4\)
and the row constant. Indeed one first gets equality at \(T(qp)\)
by size. All augmented entries have absolute value \(O(2^{2t})\).
For any three observations let \(D\) be the determinant of the
normals and \(A\) the vector of Cramer numerators. We have
\(A\equiv DT(p)\bmod p\) for all these primes, and
\(\max(\|A\|,|D|)\le2^{7t}\). The product of the primes up to
\(X\) is at least \(2^{cX}\) with an absolute \(c>0\) by
Chebyshev's bounds. Thus if \(D\ne0\), (1) gives an integer solution.
If \(D=0\), the product forces \(A=0\). This proves rank.

For the second assertion let \(L\ne0\) be the cross product of the
two normals. Suppose \(P/E\) has the stated height, lies on the
line and satisfies \(F(P)=nE^3,\ L\cdot J(P)=0\). Put
\(f=F(L)\) and \(d=P\cdot J(L)\). For any prime not dividing
\(E\) or a chosen nonzero entry of \(L\), the line contains
\(T(p)\) modulo \(p\). Write \(E T(p)\equiv P+yL\bmod p\).
Then
\[
                           y^2(3d+yf)\equiv0\bmod p .
\]
The integers \(f,d\) cannot both vanish. Otherwise the fifth-power
identity [Block.coordinate](Dec29BlockCoefficient.lean) at \(P,L\)
forces \(L=0\), since \(F(P)\ne0\) and each
\(F(P)-P_i^3\ne0\). Remove primes dividing the nonzero one of
\(f,3d\), taking \(f\) when possible. Then the point at every
remaining prime comes from \(P/E\) or, if \(f\ne0\), from
\((fP-3dL)/(fE)\). These centers and the product of the excluded
integer factors have height \(2^{O_a(t)}\). One of the two centers
therefore agrees on primes of total product at least
\(2^{cX/4}\), for \(C_a\) large enough. This gives
\(\gg X/\log X\) primes and (1), a contradiction. This proof
allows \(F(L)=0\).

## Verification scope

The projected vector and elimination are used as mathematical
facts from earlier Lean modules. The multiplier lemma, assembly
of the prime criterion and its rank consequences are paper arguments.
There is no claim of a Lean verification of this note or a proof
of the full conjecture.
