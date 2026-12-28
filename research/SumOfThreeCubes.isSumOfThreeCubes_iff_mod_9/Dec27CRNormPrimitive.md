# Primitive projective lifts by two secants

Let \(n\) be cube-free with \(v_3(n)=1\), \(\theta^3=n\),
\(K=\mathbb Q(\theta)\), and \(N\) the cubic norm.

**Theorem on paper.** There exist \(A_1,A_2,A_3\in\mathbb Z[\theta]\)
and \(s,d\in\mathbb Z\), \(d\ne0,\ 3\nmid d\), with
\[
 A_1A_2A_3=s-d\theta,\qquad 3NA_1+3NA_2+NA_3=6s,
 \qquad \gcd(s-NA_1,s-NA_2,s-NA_3/3,d)=1.                           \tag{1}
\]
In particular the linear integral tangent lift in
[Dec27CRNormLinear](Dec27CRNormLinear.md) has a primitive starting point.
The scale in (1) is the actual common denominator of the rational triple.
It can be taken coprime to any prescribed odd integer. This argument does
not use a Hasse principle, and does not give \(d=1\).

## The secant polynomials

Write \(X=(x_1,x_2,x_3,d_X)\) for a point on the cone
\(\mathcal F(X)=F(x)-nd_X^3=0\), with \(F(x)=\sum x_i^3\).
Use \(X^2Y=\sum x_i^2 y_i-nd_X^2d_Y\),
\(s_X=\sum x_i,\ W_X=s_X-d_X\theta\), and
\(m_i(X)=c_i(s_X-x_i)\) for \((c_1,c_2,c_3)=(1,1,3)\).
Thus \(\prod m_i(X)=N(W_X)\).
The homogeneous secant is
\[
             X*Y=(XY^2)X-(X^2Y)Y .
\]
It has degree two in each input. For \(Z=X*Y\) set
\(H_i=m_i(Y)W_X-m_i(X)W_Y\). Then
\[
 \prod H_i=3W_X W_Y W_Z,\qquad
 N H_i=3m_i(X)m_i(Y)m_i(Z).                                          \tag{2}
\]
For the first identity expand \(\mathcal F(W_XY-W_YX)\).
This vector has \(W=0\), so the cubic is minus the product of its
three \(m_i\). For the second use the affine
[chord identity](Dec27CRThreeNorm.md) and
\(F(d_Yx-d_Xy)=3d_Xd_Yd_Z\).
Both identities are checked over arbitrary commutative rings as
[secant_product and secant_norms](Dec27TriSecant.lean).
The [generalized identities](Dec27TriChord.lean) work on the entire
threefold \(uvw=s^3-nd^3\), without imposing the linear trace condition.

Use now a lift \(A_i\) with \(\prod A_i=W_P,\ NA_i=m_i(P)\),
and a family \(B_i(u)\) over \(K\) with
\(\prod B_i(u)=W_{Q(u)},\ NB_i(u)=\lambda_i m_i(Q(u))\),
where \(\lambda_i\in\mathbb Q^\times,\ \prod\lambda_i=1\) are constant.
Write \(Q=Q(u),\ Q'=Q(w),\ B_i=B_i(u),\ B_i'=B_i(w)\).
The points and their lifts are
\[
\begin{aligned}
 R&=P*Q,& C_i&=\lambda_i^{-1} B_i^\# A_j A_k-A_i^\# B_jB_k,\\
 T&=R*Q',&
 D_i&=\tfrac13\left(\lambda_i^{-1}(B_i')^\# C_j C_k
                                 -\lambda_i C_i^\# B_j' B_k'\right).
\end{aligned}                                                        \tag{3}
\]
Here \(\#\) denotes the cubic adjugate, and \(i,j,k\) are distinct.
In fact \(C_i=H_i(P,Q)/(A_iB_i)\). By (2),
\(\prod C_i=3W_R,\ NC_i=3m_i(R)/\lambda_i\).
Thus \(D_i=H_i(R,Q')/(C_iB_i')\), giving
\[
                 \prod D_i=W_T,\qquad ND_i=m_i(T).                    \tag{4}
\]
In particular on setting \(w=u\) we have
\[
                  T=(P Q^2)^3P,\qquad D_i=(P Q^2) A_i.                \tag{5}
\]
The first identity follows from the two polar products of \(R,Q\),
and the second from \(H_i(R,Q)=(P Q^2)H_i(P,Q)\).
These are identities between polynomials.

## Inputs

Use a variable \(r\) and the Ryley polynomials
\[
 a=n^2+3r^3,\quad A_1=a,\quad A_2=6r^2\theta^2-a,\quad A_3=6nr\theta,
 \quad s_P=36n^2 r^3 a,\quad d_P=6nr a^2 .
\]
Then \(\prod A_i=W_P,\ NA_i=m_i(P)\) on taking \(p_i=s_P-NA_i/c_i\).
This follows by expansion, or from the Ryley formula in
[Dec27CRNormTangent](Dec27CRNormTangent.md). The projective curve
has no basepoints at finite \(r\). At \(r=0\), \(NA_1\ne0\), and at
\(a=0\), \(NA_3\ne0\). It is not contained in a plane. Indeed its
affine coordinates are an invertible linear recombination of
\(H=a/(6nr),\ S=r/H,\ J=n/(3H^2)\).
The four functions \(1,H,S,J\) are linearly independent by looking
at the simple and double poles at a root of \(a\), and the pole at 0.

Choose a rational affine point \(X=(x_1,x_2,x_3,1)\) integral at 3 with
\(x_1\equiv x_2\bmod9,\ x_1\ne x_2\).
The [bounded charts](Dec27CRThreeNorm.md) give the congruence.
If necessary perturb by a tangent direction reducing to \((1,1,1)\)
at 3. This preserves the congruence by (6) there and a generic such
direction gives distinct coordinates. Let
\[
 v_u=(1,1+3u,-(x_1^2+x_2^2(1+3u))/x_3^2),\qquad
 Q(u)=F(v_u) X-3(xv_u^2)(v_u,0).
\]
Choose constants \(b_i\in K^\times\) with
\(\prod b_i=W_X^\#/W_X\), and take
\[
 B_i(u)=b_i\left(t-W_X(t-(v_u)_i)/(s_X-x_i)\right),\qquad
 t=\sum (v_u)_i,\qquad \lambda_i=Nb_i/m_i(X).
\]
The norm and product identities in the
[linear tangent calculation](Dec27CRNormLinear.md) show that these
polynomials satisfy the required hypotheses. Those identities use no
integrality, and the chosen product of the \(b_i\) supplies the factor
\(W_X^\#/W_X\) in the calculation.

The tangent curve is a nonconstant plane cubic, with no basepoint.
A basepoint would give a line on the surface through \(X\), with both
\(xv_u^2=0\) and \(F(v_u)=0\). Over an algebraic closure the only lines
on this surface come from pairing the four coordinates so their two
cubic sums vanish separately. Indeed the cubes of up to four distinct
projective binary linear forms are independent, by the Vandermonde
determinant. No such line contains \(X\), since one coordinate of \(x\)
would have cube equal to \(n\). The tangent plane section is therefore
irreducible. If reducible, its singularity at \(X\) would require a
line component through \(X\), since an irreducible conic is smooth.

## No common polynomial factor

The four entries of \(T(r,u,w)\) have no common nonconstant factor even
over an algebraic closure. First \(R(r,u)\) vanishes only at finitely
many pairs. Indeed a secant vanishes only for equal projective points
or two points on a line on the surface. The two distinct irreducible
curves intersect in a finite set and neither is a line.

The image of \(R\) is not contained in the tangent plane at \(X\).
At \(r=0\) the projective point \(P\) is the flex \((1,-1,0,0)\),
hence the secant gives \(Q(u)\) with its first two coordinates swapped.
This is a cubic spanning a different plane, since \(x_1^2\ne x_2^2\).
It follows also that the image of \(R\) is not contained in any line.

If an irreducible divisor of parameter space forced \(T=0\), its generic
point would have \(R,Q'\) defined. For a common line on the surface,
\(Q'(w)\) must be on a fixed one of the finitely many lines, fixing \(w\)
to one of finitely many values. Then \(r,u\) would be unrestricted and
\(R\) would have to be on that line identically. For equality \(R=Q'\)
projectively, \(R\) would lie in the tangent plane at \(X\), imposing a
nonzero polynomial condition on \(r,u\) alone. Thus the divisor would
be independent of \(w\), yet \(Q'(w)\) would be constant on it.
Both alternatives are impossible.

## Local choices away from 3

Fix a finite set \(S_*\) containing \(2,3\), the primes of the prescribed
odd modulus, the denominators of all scalar coefficient polynomials in
\(T,D_i\), and all primes at most the maximum of their total degrees.
For each \(p\in S_*\setminus\{3\}\) we prescribe an open set of integral
\(r,u,w\) and an exponent \(\ell_p\in\mathbb Z\) such that
\(T/p^{3\ell_p}\) is integral and primitive at \(p\), and
\(D_i/p^{\ell_p}\) integral in the power basis. For odd \(p\) we
also require \(d_T/p^{3\ell_p}\) a unit.

Use (5) at \(w=u\). Choose \(r\) as follows.
For \(p\nmid6n\), take \(r\) a unit with \(a\) a unit, possible
since \(p-1>3\). Then \(d_P\) is a unit. For \(p>3,\ p\mid n\),
put \(e=v_p(n)\) and take \(v_p(r)=e\). Then \(v_p(a)=2e\),
all \(A_i\) are divisible by \(p^{2e}\) and \(v_p(d_P)=6e\).
For \(p=2\) take the parity of \(r\) opposite that of \(n\), so
\(a\) is odd. Then \(s_P\) is even and \(p_1=s_P-a^3\) is odd.

In these open sets choose \(r,u\) with \(P Q^2\ne0\), which is
possible since \(P\) spans projective space and \(Q\) is nonzero.
Take \(\ell_p=v_p(P Q^2)\) plus the exponent \(2e\) in the case
\(p>3,\ p\mid n\). All requirements persist near \(w=u\) by continuity.

## The choice at 3

Use affine coordinates for the intermediate computations in this section.
Write \(x_i\equiv\epsilon\bmod3,\ \epsilon\in\{1,-1\}\), so
\(n/3\equiv\epsilon\bmod3\). Let \(Q_0,Q_1\) be the affine points
from \(u=0,1\), respectively. Write \(E=(1,-1,0),\ \mathbf1=(1,1,1)\).
We claim that
\[
                 Q_1-Q_0\equiv9\epsilon(\mathbf1+E)\pmod{27}.           \tag{6}
\]
Indeed \(Q_u=x+3k_u v_u,\ k_u=-xv_u^2/F(v_u)\),
\(k_u\equiv\epsilon\bmod3\) as in the
[common twist argument](Dec27CRThreeNorm.md).
Put \(v'=(0,1,-x_2^2/x_3^2)\), so \(v_1=v_0+3v'\).
Then \(F(v_1)/3\equiv F(v_0)/3\equiv1\bmod3\), and the two quotients
agree modulo 9 because \(v_0^2v'\equiv0\bmod3\). Also
\[
 xv_0v'=x_2-x_2^2(v_0)_3/x_3\equiv x_2+2x_2^4/x_3^3
           \equiv3\epsilon\bmod9,\qquad x(v')^2\equiv2\epsilon\bmod3 .
\]
Here we used \(x_1\equiv x_2\bmod9\) and \(x_2^3\equiv x_3^3\bmod9\).
It follows that \(k_1-k_0\equiv3(2\epsilon)\bmod9\), giving (6).

Take \(r=3\lambda\ne0\) with \(\lambda\) integral at 3 and set
\(t=1/H\), so \(t/3\equiv-\epsilon\lambda\bmod3\).
Write \(\delta=x_2-x_1=(Q_0)_2-(Q_0)_1\) and
\(\beta=(Q_0)_1+(Q_0)_2\). In the affine Ryley formula,
\(S=rt,\ J=nt^2/3\) are both divisible by 9. Therefore
\[
 V=t(P-Q_0)\equiv-E-tQ_0\bmod27,\qquad
 R=Q_0-\frac{Q_0^2 V}{Q_0V^2+tQ_0^2V}\,V
   \equiv Q_0+(\delta-tn/\beta)E\bmod27 .
\]
In fact the numerator is \(\delta\beta-tn\bmod27\), divisible by 9,
and the denominator is \(\beta\bmod3\), a unit. We can choose
\(\lambda\bmod3\) so \((\delta-tn/\beta)/9\equiv\epsilon\bmod3\).
Now \(U=(Q_1-R)/9\equiv\epsilon\mathbf1\bmod3\). Thus \(F(U)\)
has valuation 1 and \(RU^2\) is divisible by 3. The last secant
\[
                 T=R-(9+3RU^2/F(U))U
\]
in affine coordinates is integral at 3.

Return to the homogeneous formulas. The four entries of \(P\) have
minimum valuation 6 since \(v_3(a)=2,\ v_3(d_P)\ge7,\ v_3(s_P)>6\),
and the normalized point reduces to a flex with last coordinate zero.
The four entries of \(Q(0),Q(1)\) each have minimum valuation 1,
since \(F(v_u)\) has valuation 1. The first secant \(R\) has minimum
valuation \(2(6+1)=14\), attained on the last coordinate, since after
removing the input scales the product \(P^2 Q(0)\) is a unit at the
flex. In \(T=R*Q(1)\) the input scales contribute \(2(14+1)=30\).
For the affine inputs the fourth coordinate of the homogeneous secant
is \(F(R-Q_1)/3\), of valuation 6. Hence \(v_3(d_T)=36\) with all
entries divisible by \(3^{36}\) by the affine integrality just proved.
By (4), \(v_3(ND_i)\ge36\). Since \(Y^3-n\) is Eisenstein at 3,
the three power-basis coefficients of \(D_i\) are divisible by \(3^{12}\).
This gives the desired conditions with \(\ell_3=12\), on a nonempty
open set.

## Simultaneous primitivity

Here is the elementary avoidance argument for completeness.
Outside \(S_*\) there is a choice of integer parameters modulo each
prime at which the four entries of \(T\) do not vanish simultaneously.
Enlarge \(S_*\) before the local prescriptions to include any primes
where a chosen nonzero entry of \(T\) vanishes identically as a polynomial
modulo \(p\). Elsewhere use that this polynomial has degree less than \(p\).

Choose an integral parameter vector \(z_0=(r,u,w)\) in all prescribed
open sets by CRT. For the finitely many primes outside \(S_*\) with
\(T(z_0)=0\bmod p\), choose a vector \(b\) so
\(T(z_0+b)\ne0\bmod p\). Require \(b\) divisible by sufficiently high
powers at \(S_*\) to stay within all the chosen open sets.
We can also choose \(b\) so the line \(z_0+y b\) misses the common
zero set of \(T\) over an algebraic closure. That set has dimension
at most one in affine three-space by the absence of a common factor,
and does not contain \(z_0\). Its projection from \(z_0\) to the
projective plane of directions has closure of dimension at most one.
A full congruence class of integer vectors is Zariski dense.

The four polynomials in \(y\) have gcd one over \(\mathbb Q\), so a
polynomial Bézout identity with denominators cleared gives a nonzero
integer combination in \(\mathbb Z[y]\) after also clearing the fixed
denominators of \(T\). Hence only finitely many primes outside \(S_*\)
can ever divide all four values. For each such prime one of \(y=0,1\)
works by construction. Choose \(y\) by CRT. With
\(g=\prod_{p\in S_*}p^{\ell_p}\), the output \(T/g^3,\ D_i/g\)
is now integral everywhere, with primitive coordinates, and (4)
gives (1).
