# A determinant Fourier transform with three positive coordinates

For any finite field of size \(q\), take a nontrivial additive character
\(\psi\) and a nontrivial multiplicative character \(\chi\), extended by
zero at zero. Put \(G=\sum_t\chi(t)\psi(t)\).
The family below satisfies
\[
 \sum_{u,x}\chi(D(x,u,0))\psi(u\cdot v+x\cdot h)
             =G^3\sum_a\bar\chi(D(a,v,h)).                          \tag{1}
\]
All free letters \(u,x,v,h,a\) are triples. In particular at \(h=0\)
the ordinary three-dimensional Fourier transform of
\(u\mapsto\sum_x\chi(D(x,u,0))\) returns the same function for
\(\bar\chi\), multiplied by \(G^3\).

The cubic at \(u=h=0\) is \(F(x)=x_1^3+x_2^3+x_3^3\).
There is also a fixed-level version with three-variable Kloosterman
sums, including all prime powers of unit level and a three-dimensional
theta transformation. These statements concern complete sums.
They do not give a lower bound for a small representative at one
fixed integer level.

## Origin of the calculation

The split \(E_6\) theta construction gives a reason to use precisely
one matrix, its adjugate and two scalar coordinates. The nonzero
rank-one characters in the first coordinate chart are
\((1,X,X^\#,\det X)\). Restriction to the \(G_2\) Heisenberg quotient
gives \((1,\operatorname{tr}X,\operatorname{tr}X^\#,\det X)\).
At \((1,0,0,n)\) for noncube \(n\) the matrices form one rational
conjugacy orbit. See [Xiong, pp. 242–243](https://msp.org/pjm/2017/289-1/pjm-v289-n1-p09-s.pdf#page=8),
especially the description preceding Lemma 3.2.

The additional three linear tests from [Dec26GCMatrix](Dec26GCMatrix.md)
cut out the required plane inside this orbit. The conjugacy average
does not impose those tests at a specified lattice. The calculation
here works in the matrix space before taking the conjugacy average.
The proofs below need no automorphic input.

## The full orthogonal lattice

Use \(M(x)\) of Dec26GCMatrix and set
\[
\begin{aligned}
 K(u)&=\begin{pmatrix}u_1&0&u_3-u_2\\u_3-u_2&u_3&0\\0&0&u_2\end{pmatrix},
 &Y(h)&=\begin{pmatrix}0&0&-h_3\\h_2&0&-h_1\\0&0&0\end{pmatrix},\\
 A(x,u,h)&=M(x)+K(u)+Y(h),&D(x,u,h)&=\det A(x,u,h).
\end{aligned}
\]
These are unimodular coordinates on the full matrix lattice. The
pairing is
\[
 \operatorname{tr}(A(a,v,h)A(x,u,b))=a\cdot b+u\cdot v+x\cdot h.        \tag{2}
\]
Thus \(b=0\) is exactly orthogonality to the three-cubes plane. On this
lattice \(L\), the form \(\operatorname{tr}(X^2)\) is \(u\cdot u\)
and \(L^\perp=M(\mathbb Z^3)\). In particular the linear trace
condition in the earlier criterion is automatic at norm zero over
the integers.

At **every integer** \(n\), there is an integral element of \(L\)
of determinant \(n\) and norm one. Indeed
\[
       D((t,-t,c),(u,0,0),0)=c^3-uc^2-3uct.
\]
For \(n\equiv0,1,2\bmod3\) take \((c,u)=(1,1),(-1,1),(1,-1)\)
respectively and solve for \(t\). Thus the least attainable norm is
either zero or one, even without an admissibility assumption.
The norm-one construction usually has nonzero trace, unlike
[Dec27GETransverse](Dec27GETransverse.md).

There is a rank-one basis on the quotient over the rationals. Put
\[
 R_1=3e_{11},\quad R_2=(-2,2,1)^t(0,1,1),\quad
 R_3=(0,1,1)^t(2,1,2),\qquad
 B(x,u)=M(x)+\sum_i u_i R_i .
\]
Then \(3A(x,u,0)=B(3x+(u_2+u_3,2u_2,2u_3),u)\).
Writing \(s=\sum_i x_i\), one has
\[
 \det B(x,u)=F(x)+3\sum_i u_i\big(4x_jx_k-s(x_j+x_k)\big)
              +6\sum_{i<j}u_i u_j(x_i+x_j)+3u_1u_2u_3,
\]
where \(\{j,k\}\) is complementary to \(i\) in the first sum.
Thus the determinant has degree at most one separately in each
rank-one coordinate. This change of coordinates involves a factor
of three, whereas (1) and (2) use the original integral lattice.

[Dec29FXFrame.lean](Dec29FXFrame.lean) checks the lattice coordinates
at \(h=0\), norm, rank-one change of basis, determinant expansion,
zero test and the uniform norm-one construction. The full coordinates,
pairing and (1) are checked in
[Dec29FXWitt.lean](Dec29FXWitt.lean).

## A general slice formula

Over any finite commutative ring \(R\) of size \(q\) with a primitive
additive character \(\psi\), use
\(\widehat f(B)=\sum_X f(X)\psi(\operatorname{tr} BX)\).
By (2) and orthogonality in \(a\),
\[
 \sum_a\widehat f(A(a,v,h))
   = q^3\sum_{u,x} f(A(x,u,0))\psi(u\cdot v+x\cdot h).                \tag{3}
\]
For \(f(X)=\chi(\det X)\) over a finite field one has
\[
 \widehat f(B)=q^3 G^3\bar\chi(\det B).
\]
This gives (1). For singular \(B\), invariance under \(X\mapsto PX\)
with \(BP=B\) and \(\chi(\det P)\ne1\) forces the transform to vanish.
Such \(P\) is obtained by scaling a line in \(\ker B\) along a complement.
For invertible \(B\), change variables to reduce to \(B=I\). The
calculation there is the Mellin transform of (4) below, which is
\(q^3G^3\) by expanding the three Gauss sums.

## The Kloosterman kernel

For any \(n\in R\), put
\[
 K(n)=\sum_{s,t\in R^\times}\psi(s+t+n/(st)).
\]
Even when \(n\) is a nonunit,
\[
                  \sum_{\det X=n}\psi(\operatorname{tr} X)=q^3K(n). \tag{4}
\]
Indeed, impose the determinant by an additive sum and sum over the last
row. To survive, the leading \(2\times2\) block must have unit
determinant \(m\) and the other two entries of the last column must be
zero. This gives the factor \(q^2\psi(n/m)\). The same elimination
on the two-row block gives \(q\sum_{s\in R^\times}\psi(s+m/s)\).
The change from \(m\) to \(st\) proves (4).

[Dec29FXDetFourier.lean](Dec29FXDetFourier.lean) proves (4) with
the reciprocal variables expressed by product equations in \(R\).
[Dec29FXGauss.lean](Dec29FXGauss.lean) identifies the matrix sum
and checks the field Mellin transform and singular and invertible cases.
The remaining fixed-level and real Gaussian calculations are on paper.

## The transform at fixed level

For \(q=p^k\), \(R=\mathbb Z/q\), \(\psi(t)=\exp(2\pi i t/q)\),
assume \(p\nmid n\). Define
\[
 \begin{aligned}
 H_k(v,h)&=\sum_{u,x}\mathbf1_{D(x,u,0)=n}\psi(u\cdot v+x\cdot h),\\
 J_k(v,h)&=\sum_a K\big(nD(a,v,h)\big).
 \end{aligned}
\]
For \(k\ge2\),
\[
 H_k(v,h)=J_k(v,h)+p^5\mathbf1_{p\mid(v,h)} H_{k-1}(v/p,h/p).        \tag{5}
\]
This includes \(p=2,3\). At \(k=1\), with
\(R(v,h)=\#\{a:\operatorname{rank} A(a,v,h)\le1\}\),
\[
 H_1(v,h)=J_1(v,h)-p^2 R(v,h)+(p^5-p^3)\mathbf1_{(v,h)=0}.           \tag{6}
\]
For \(p\ne3\), \(R(0,0)=1\), since rank at most one would make all
three first derivatives of \(F\) vanish. Also \(R(v,0)=0\) unless
\(v_1v_2+v_2v_3+v_3v_1=0\), by the second characteristic coefficient
of \(A(a,v,0)\).

Here is the calculation. For \(f=\mathbf1_{\det=n}\), an invertible
\(B\) gives \(\widehat f(B)=q^3 K(n\det B)\) by (4). For \(k\ge2\)
the Kloosterman kernel vanishes on nonunits by translating \(s\)
by \(p^{k-1}\). If \(B\) is primitive but singular modulo \(p\), then
\(\widehat f(B)=0\). In fact averaging \(X\mapsto X(I+p^{k-1}Z)\)
over all traceless \(Z\bmod p\) forces \(BX\bmod p\) to be scalar,
which is impossible. The transformation preserves \(\det X\) modulo
\(q\) since \(2(k-1)\ge k\).
For \(B=pB'\), the transform is \(p^8\) times the one at \(B'\)
modulo \(p^{k-1}\), because each invertible matrix of determinant \(n\)
there has \(p^8\) such lifts. Applying (3), the nonprimitive terms in
\(A(a,v,h)\) occur exactly for \(p\mid(a,v,h)\). This proves (5).

Over a field, if \(B\) has rank 2 or 1 use determinant-one row and
column changes to put it into the form
\(\operatorname{diag}(C,1)\). The last-row calculation gives
\[
 \widehat f(B)=p^2\sum_{m\ne0}\psi(n/m)
                \sum_{\det Z=m}\psi(\operatorname{tr} CZ)
\]
with \(Z\) of size two. For rank-one \(C\) the inner sum is \(-p\),
by reducing to \(C=e_{11}\) and summing over the nonzero first row.
For \(C=0\) it is \(p(p^2-1)\). At \(B=0\) the answer is
\(|\mathrm{SL}_3(\mathbb F_p)|=p^3(p^3-1)(p^2-1)\).
Since \(K(0)=1\), the combined formula is
\[
 \widehat f(B)=p^3K(n\det B)-p^5\mathbf1_{\operatorname{rank}B\le1}
                      +(p^8-p^6)\mathbf1_{B=0}.
\]
This proves (6).

## An ordinary theta transformation

At a prime \(p\), use \(\psi\) as in (6) and let
\(S_\chi(u,h)=\sum_x\chi(D(x,u,h))\). For \(t>0\), Poisson summation
in the three positive coordinates and (1) give
\[
 \sum_{u\in\mathbb Z^3} e^{-\pi t|u|^2}
     \sum_{x\bmod p}\chi(D(x,u,0))\psi(x\cdot h)
  =\frac{G^3}{p^3 t^{3/2}}
     \sum_{v\in\mathbb Z^3}e^{-\pi |v|^2/(p^2t)}
        S_{\bar\chi}(v,h).
\]
Grouping \(u\) by residues proves the identity directly from the
ordinary Gaussian transformation in each coordinate. The same argument
works with the fixed-level indicator at any prime power by replacing
\(G^3 S_{\bar\chi}(v,h)\) by \(H_k(v,h)\) and \(p\) by \(p^k\).
At \(u=0\) the coefficient involves \(F\), and the free frequency \(h\)
permits arbitrary weights on \(x\bmod q\). To force an integral point
by the direct size argument one would still need positivity in a box
of radius \(c q^{1/3}\), with \(3c^3<1\) at sufficiently large \(q\).
