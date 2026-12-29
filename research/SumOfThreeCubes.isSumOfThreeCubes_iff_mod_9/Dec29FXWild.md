# Transfer at three and Fourier support of a quadratic statistic

Keep the determinant \(D(x,U)=\det A(x,U,0)\) of [Witt](Dec29FXWitt.md).
In these formulas \(x=(x_1,x_2,x_3),\, U=(u,v,w)\),
\(F=\sum x_i^3,\ s=u+v+w,\ e=uv+vw+wu\).
Put
\[
 Q(x)=-x_1(x_2+x_3)-(x_2-x_3)^2,\qquad
 e_k(z)=\exp(2\pi i z/3^k).
\]
Write \(a\in\mathbb Z_3^\times\),
\(S_k(U)=\sum_{x\bmod 3^k}e_k(aD(x,U))\) and
\(G_k(b)=\sum_{x\bmod 3^k}e_k(bQ(x))\) for unit \(b\).
All triple sums are unnormalized.

For the wild prime the complete determinant transform admits a
three-step recurrence with just two multipliers. There is a consequence
for the **primitive** \(x\)'s at the original fixed level \(F=n\).
For \(k>d\ge2,\ 3\nmid b\) one has
\[
 \boxed{\quad
 \sum_{\substack{x\bmod 3^k,\ x\not\equiv0\bmod3\\
                 F(x)\equiv n\bmod3^k}} e_d(b Q(x))\ne0
 \quad\Longleftrightarrow\quad
 3^d\mid n\quad\text{or}\quad (d=2,\ n\equiv\pm1\bmod9).
 \quad}                                                        \tag{1}
\]
The highest digit \(d=k\ge2\) always gives zero. For example, for
\(n\equiv\pm3\bmod9\) the statistic \(Q\) is exactly uniform on
the coset \(1+3\mathbb Z/3^k\mathbb Z\). For a prime \(p>3\) at
which \(n\) is a noncube unit, all Fourier coefficients of \(Q\)
on \(F=n\bmod p^k\) of conductor \(p^d,\ d\ge2\), also vanish.

These are complete local sums. They do not by themselves show existence
of an integral representative of \(F=n\).

## Formulas for the determinant

For all \(k\ge1\), writing \({\bf1}=(1,1,1)\),
\[
 S_k(U+t{\bf1})=e_k(a(te+t^2s+t^3)) S_k(U).                       \tag{2}
\]
For \(3\nmid s\), there is a unique \(\lambda\in\mathbb Z_3\)
solving \(3\lambda^2-2s\lambda+e=0\), by the simple linear reduction.
Put \(c(U)=\lambda^2(s-2\lambda)\). Then
\[
 S_k(U)=e_k(ac(U))\,G_k(as)
 \begin{cases}
 e_1(a/s),& k=1,\\
 1,& k\ge2 .
 \end{cases}                                                      \tag{3}
\]
Here \(G_{2j}(b)=3^{3j}\) and
\(G_{2j+1}(b)=3^{3j+1}(1+2e_1(-b))\).
For \(3\mid s\) and \(U\) nonconstant modulo 3,
\(S_1(U)=27\) and \(S_k(U)=0\) at all larger \(k\).

In the remaining case reduce by (2) to \(U=3V\).
With \(s'=s(V),\ e'=e(V)\),
\[
\begin{aligned}
 S_1(3V)&=0,\\
 S_2(3V)&=27\sum_{x\in\{0,1,-1\}^3}e_2(a(F(x)+3s'Q(x))),\\
 S_3(3V)&=3^6\begin{cases}
 1,&3\mid s',\\
 3+e_3(a(5(s')^3-9s'e')),&3\nmid s',
 \end{cases}\\
 S_k(3V)&=3^{6+{\bf1}_{3\nmid s'}}S_{k-3}(V),\qquad k\ge4 .
\end{aligned}                                                     \tag{4}
\]
In particular \(S_k(TU)=S_k(U)\) for every integral orthogonal
transformation \(T\) of the three-adic dot product fixing \({\bf1}\).
Indeed \(T\) preserves \(s,e\) and every scalar residue, and commutes
with the reduction to \(V\) if one uses the same shift. By Fourier
inversion and reduction of nonprimitive characters, the entire
distribution of \(D\) has this symmetry at every \(k\).

## Stationary residues

The cubic expands as
\[
 D=F+sQ+3B_U+L(U)\cdot x+uvw,\quad
 L(U)=(-(v-w)^2,(w-v)(u-v),(v-w)(u-w)),
\]
where
\(B_U=wx_1x_2+vx_1x_3+vx_2^2+wx_3^2-(v+w)x_2x_3\).
Translation of \(U\) by \(t{\bf1}\) adds \(te+t^2s+t^3\).
The Hessian \(H\) of \(Q\) is
\[
 H=\begin{pmatrix}0&-1&-1\\-1&-2&2\\-1&2&-2\end{pmatrix},
 \qquad \det H=8 .
\]
For \(k\ge2\) shifting \(x\) by \(3^{k-1}\) times a coordinate vector
kills the contribution of any residue with \(\nabla D\ne0\bmod3\).
This gradient modulo 3 is \(sHx+L(U)\). If \(3\mid s\) with \(U\)
nonconstant modulo 3, its entries \(u,v,w\) permute \(0,1,-1\)
and \(L(U)\equiv-{\bf1}\). This proves the claims for this case
since \(F(x)\equiv\sum x_i\bmod3\).

For \(3\nmid s\) there is a unique stationary residue. It has a
unique stationary lift by invertibility of the Hessian. We compute
its value below. Centering at the lift gives, exactly,
\[
    D-D_* = sQ(y)+3B_U(y)+3x_*\cdot y^{[2]}+F(y)
\]
where \(y^{[2]}\) denotes the coordinate squares and \(x=x_*+y\).
For \(k=1\) complete the square in \(sQ(y)+\sum y_i\).
The stationary point of this quadratic polynomial is
\((1,\tfrac12,\tfrac12)/s\), giving constant \(1/s\).
For \(k\ge2\) only \(y=3z\) contributes. Divide the new polynomial
by 9 and reduce the conductor by two. This gives a factor \(3^3\)
from the unused digits. Its reduction is \(sQ(z)\), with the new
cubic part zero modulo 3. Repeating proves that the centered sum
equals \(G_k(as)\). The Gauss formula follows by the same two-step
reduction and the determinant-one quadratic matrix \(H/2\), using
\((1+2e_1(b))^2=-3\) for a unit \(b\).

For \(U=3V\) all first and second derivatives are divisible by 3.
Modulo 3 the divided gradient is
\[
       g(x)=\tfrac13\nabla D(x,3V)\equiv x^{[2]}+s'Hx .
\]
For \(k\ge3\) translate by \(3^{k-2}\) times a coordinate vector.
The second and third Taylor terms vanish modulo \(3^k\), so only
zeros of \(g\bmod3\) contribute. If \(3\mid s'\) there is only zero.
Otherwise the four residues are
\[
       0,\qquad (-s',0,s'),\qquad(-s',s',0),\qquad(s',-s',-s').
                                                                    \tag{5}
\]
To check this, scale to \(s'=1\), put \(X=x_1,Y=x_2,Z=x_3\)
and use \(Y+Z=X^2\). Subtracting the last two equations gives
\((Y-Z)(Y+Z-4)=0\). At \(X=0\) this forces \(Y=Z=0\).
At \(X=\pm1\), \(Y+Z=1\), and the second equation reduces to
\(Y^2-Y+2-X=0\bmod3\), giving the other three residues.
The first three in (5) have invertible divided Hessian.
Indeed their quadratic parts \(s'Q(y)+x\cdot y^{[2]}\bmod3\)
are cyclic permutations of \(s'Q(y)\).

For the last residue put \(x=(s',-s',-s')+3X\).
For \(j=2,3\) and coordinate vectors \(e_i\), the exact identity
\[
 D(x+t(e_1-e_j),3V)-D(x,3V)
     =9t(s'(V_1-V_j)+3r)+9t^2 r'
\]
holds with integral \(r,r'\), by expansion. In at least one direction
\(V_1-V_j\) is a unit. This both excludes a stationary lift and kills
the sum on the residue for every \(k\ge4\) by taking \(t=3^{k-3}\).
At \(k=3\) the value is constant on this residue and is
\(5(s')^3-9s'e'\bmod27\).

## Critical values from the conic

Suppose \(s'=s(V)\) is a unit and let \(\lambda\) be the root
for \(V\) in (3). Then \(W=V-\lambda{\bf1}\) has \(e(W)=0\) and
unit sum. Exactly one of its coordinates is nonzero modulo 3,
as follows by enumerating the residues with \(e=0\) and unit sum.
We can write
\[
 W=h(ab,-b(a+b),-a(a+b)),\qquad h\in\mathbb Z_3^\times .
\]
For instance, if \(W_1\) is a unit take \(a=1,\ b=-1-W_2/W_1\)
and \(h=W_1/b\). The third entry follows from \(e(W)=0\).
The other cases use cyclic permutation of \((a,b,-a-b)\).
This triple reduces to a permutation of \(0,1,-1\).

The fiber polynomial of [Pencil](Dec29FXPencil.md) is
\[
 f=r^3+2(a^2+ab+b^2)r-ab(a+b).
\]
Its reduction is \(r^3-r\), so all three roots lift separately.
Set
\[
 T=\big((a+b)^2+(a+b)r+r^2,\ 2b(a+b)-ar+r^2,\
                  2a(a+b)-br+r^2\big),\qquad Z=W/h .
\]
Direct identities give
\[
 D(T,3Z)=3f^2,\qquad
 \tfrac13\nabla D(T,3Z)=f(r+2a+2b,r-2a,r-2b).
\]
Thus each root supplies a stationary point \(x_*=hT\) of
\(D(x,3V)\) at value \(27\lambda^2(s'-2\lambda)\) by homogeneity
and the scalar shift formula, since \(e(W)=0\).
The three reductions of \(T\) are precisely
\(0,(1,0,-1),(1,-1,0)\), by substitution of the three residues
of \(r\) at each permutation above. Since \(h\equiv-s'\bmod3\)
these points account for the first three residues in (5).
Dividing the one above zero by 3 supplies the stationary lift of
\(D(x,V)\) and proves the critical value in (3).

For each of the three lifts write \(x=x_*+3y\). The phase is
\[
 D(x,3V)=27c(V)+27\big(F(y)+s'Q(y)+3 B_V(y)+x_*\cdot y^{[2]}\big).
\]
For \(k\ge4\) the three contributions coincide. At reduced conductor
\(3\) this follows from cyclic invariance of \(F\) and the three
permutations of the quadratic part. At higher conductor use the
nonsingular quadratic reduction at zero as in (3).
The residue above zero contributes \(3^6 S_{k-3}(V)\) by scaling.
For \(3\mid s'\) this same scaling applies to the only residue.
The computation at \(k=3\) uses the constant values on all surviving
residues and \(3^6\) lifts per residue. At \(k=2\) the value depends
only on \(x\bmod3\) since \(\nabla D\) is divisible by 3.
This completes (4).

## Filtering by the level \(F=n\)

For \(d\ge2,\ k\ge d,\ 3\nmid b\), put \(r=k-d\).
Use the additive expansion of \(3^k{\bf1}_{F=n\bmod 3^k}\)
with frequency \(a\bmod3^k\), now possibly a nonunit.
If \(3^r\mid a\), the reduced phase
\((a/3^r)F+bQ\) has sole stationary residue zero since \(H\)
is invertible. It contributes nothing on primitive \(x\).
This proves vanishing for \(d=k\).

Otherwise let \(a=3^{r-j}A\) with \(1\le j\le r\) and \(A\) a unit
modulo \(3^{d+j}\). The reduced phase is
\[
        AF(x)+3^j bQ(x)=A D(x,(3^j b/A,0,0)).
\]
For \(j\ge2\) the only contributing residue is again zero by the
divided gradient. For \(j=1\) omit the zero residue in (4).
Equivalently, the left-hand sum inside (1) equals
\[
 3^{-k+3(r-1)+6}\!
 \sum_{A\bmod3^{d+1}}^\times e_{d+1}(-nA)
 \begin{cases}
       2+e_3(5 b^3/A^2),&d=2,\\
       2e_1(1/b)\,G_1(b),&d=3,\\
       2G_{d-2}(b),&d>3 .
 \end{cases}                                                       \tag{6}
\]
Indeed \(V=(b/A,0,0)\) has \(\lambda=0\) in (3), and the extra
phase there is \(e_1(A^2/b)=e_1(1/b)\).

The untwisted sum over units is
\(3^{d+1}{\bf1}_{3^{d+1}\mid n}-3^d{\bf1}_{3^d\mid n}\).
For \(d=2\) additionally sum \(e_3(5b^3/A^2-nA)\).
Within either unit residue modulo 3 the phase argument at \(A+3t\)
differs from that at \(A\) by \(3t(-10b^3/A^3-n)\bmod27\).
Thus the inner sum is zero unless \(n\equiv-10b^3/A^3\bmod9\).
The two residues give \(+1,-1\) in some order, and the surviving
sum has magnitude nine. This and the untwisted term never contribute
together, proving (1). For \(n\equiv\pm3\bmod9\), all coordinates
reduce to the same unit and \(Q\equiv1\bmod3\), proving the example.

## Other primes

For \(p>3\), the possible values of \(F\) on
\(\nabla(F+Q)=0\) are \(0,8/27,-64/27\).
Indeed putting \(x=(X,Y,Z)\) gives
\[
 3X^2=Y+Z,\qquad 3Y^2=X+2Y-2Z,\qquad 3Z^2=X-2Y+2Z.
\]
Set \(T=27X^3\). These equations give
\(54F=T(8-T)\) and \((Y-Z)(3(Y+Z)-4)=0\).
In the first branch \(Y=Z\) implies \(X(T-4)=0\).
In the second \(9X^2=4\), so \(T=\pm8\).

If \(F=n\) with \(n\) a noncube unit, its gradient is nonzero
and \(\nabla Q\) is nonzero by \(\det H=8\). Proportionality would
give \(\nabla(F+cQ)=0\) for some nonzero \(c\).
Scaling \(x\) by \(1/c\) would put \(n/c^3\) among the three
values above, an impossibility. Thus \((F,Q)\) has independent
gradients at every residue of \(F=n\). For every choice of lifts
of these two values one digit further, exactly \(p\) lifts of
each such triple realize both values, by the surjective linear
Taylor map. Iteration proves the stated vanishing.

## Verification

[Dec29FXWild.lean](Dec29FXWild.lean) checks the determinant expansion,
Taylor and scaling identities, the value and two direction formulas
on the extra residue, both cyclic changes of the quadratic parts,
the explicit critical lift polynomials, and the three possible values
in the last section. The character sums and lifting arguments are
paper proofs.
