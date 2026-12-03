# An exact converse for a prescribed target on the split rulings

Write $F(x,y,z)=x^3+y^3+z^3$. Suppose a nonzero integer $n$ has an integral representation with three distinct entries. Then some smooth split midpoint ruling through an integral representation of $n$ has an irreducible binary cubic and gives a monic integral Thue form $G$ with $G(1,0)=1$. The ruling can be required to belong to the family transverse to the cyclic-pair line unless the target already has one of the explicit representations below. In particular, outside these explicit families, **any** integral representation gives such a transverse unit witness. These statements start from a supplied integer representation. They leave the existence of a representation at a general prescribed admissible target open. The polynomial identities and the finite-field check have been verified in Lean. The geometric and arithmetic deductions below are paper proofs. [Checked identities](SplitRulingIntegralConverse.lean)

For the stronger transverse assertion the explicitly represented targets to set aside are cubes, values $2a^3+b^3$, and values $c^3 f(u,v)$ with $u,v$ coprime, where
$$
 -f(u,v)=(u^2-uv+v^2)^3+24u^3v^3 .
$$
The second family accounts for repeated entries. The sextic family has $O(X^{1/3}\log(2X))$ different nonzero values up to absolute value $X$, even with arbitrary $c$. Both noncube families can be tested for an individually supplied $n$. The second is an ordinary cubic Thue equation. For the third one can enumerate $c^3\mid n$ and a bounded set of $u,v$. Neither family can contain a target with $v_7(n)=1$ or $2$. Such a target has an integral representation if and only if it has a transverse monic unit witness, with its second endpoint integral as well.

## Two lines at a mark

Let $R=(x,y,z)$ have distinct entries, let $V=(y-x,z-y,x-z)=(a,b,c)$ and mark $(R,1)$. The split midpoint quadric $Q(R',h)=0$ expresses equality $F(R'+hV)=F(R')$ after removing the factor $h$. Since $abc\ne0$ and $a+b+c=0$, it is smooth and split. The mark lies on the cyclic-pair line. Its projected line contains $R$ and $(1,1,1)$. Its linear equation at $(X,Y,Z)$ is
$$
 L_0=(z-y)X+(x-z)Y+(y-x)Z .
$$
For the transverse projected line put $C(x,y,z)=-x^2 y-x^2 z-xy^2+xz^2+y^3+z^3$ and
$$
 L_1=C(x,y,z)X+C(y,z,x)Y+C(z,x,y)Z.
$$
Here is a verification including the possible branch of the projection. Set $d=a^2 x+b^2 y+c^2 z+2abc$ and $e=(x^2-y^2)X+(y^2-z^2)Y+(z^2-x^2)Z$. The tangent plane at the mark has equation $d h=e$. The identity
$$
 Q(dX,dY,dZ,e)=-3(x-y)(x-z)(y-z)L_0L_1
$$
proves the two projected line formulas when $d\ne0$. The projection center is off the quadric, so each line projects isomorphically onto a line. If $d=0$ both projected lines lie in $e=0$, and $e$ is nonzero since three distinct rationals cannot have equal squares. The left side is then $F(V)e^2$ with $F(V)=3abc\ne0$. Thus $L_0,L_1$ are both proportional to $e$, which verifies the same formulas in this branch.

By Fermat's theorem of exponent three, a rational root of the restriction of $F$ to a projected line must be one of the three rational flexes. At $(1,-1,0)$ the cyclic equation has value $-(x+y-2z)$, and the transverse equation has value
$$
 -(x+y)q(x,y,z),\qquad q(x,y,z)=x^2+xy+xz-y^2-yz-z^2 .
$$
The other two evaluations follow by cycling. If a pair sums to zero then $n$ is a cube. The cyclic restriction is reducible precisely for an arithmetic progression. Order such a progression as $(t-s,t,t+s)$ with $s\ne0$. The three transverse conics there are $-s(s+6t),-s^2,-s(s-6t)$. Thus the two lines cannot both be reducible for a noncube target unless the target is $219t^3$. In that case
$$
 219=(-8042)^3+(-4340)^3+8443^3
$$
and the three conic values at the alternative mark are $-21799791,-50964147,-151668621$, all nonzero. For a cube use the distinct triple $1=9^3+(-6)^3+(-8)^3$ and its multiples. Its cyclic line avoids the three flexes.

Choose the relevant ruling and rescale the step when replacing $V$ by its primitive direction. Its integral mark is $B_0$. Take any independent integral mark-vector $B_1$ in the two-dimensional ruling lattice. Writing $(\,\cdot\,)_R$ for the first three coordinates, the form
$$
 G(U,W)=F((UB_0+nWB_1)_R)/n
$$
has integer coefficients, leading coefficient one, and $G(1,0)=1$. Its restriction is irreducible because the rational change of plane basis is invertible. This sublattice construction also works for an imprimitive integral mark. The second endpoint is an integral triple of linear forms on this lattice. If the cyclic line was selected, its two endpoints are permutations. On transverse lines the unit witness itself is permitted to specialize to a permutation.

## The definite sextic and its prime divisors

Consider $q(x,y,z)=0$ with distinct coordinates. Put $U=y-x,V=z-x$. The conic equation gives $2(U+V)x=-(U^2+UV+V^2)$. One has $U+V\ne0$, since otherwise the right side is $-U^2$. Taking $(u,v)$ proportional to $(U,V)$ and primitive gives the projective coordinates
$$
 (-(u^2+uv+v^2),\ u^2+uv-v^2,\ -u^2+uv+v^2).
$$
These three integers have gcd one. The first is odd, and any odd common prime would divide their differences $2u(u+v)$ and $2v(u+v)$. It would divide $u+v$ and then $u^2$ and $v^2$. Hence every integral point off the diagonal is an integral multiple of this parametrization. Its cube sum is precisely $f$. Conversely every such parameter supplies an actual integer representation.

For $A=u+v$, $B=u-v$ one has
$$
 -64f=A^2((5A^2-7B^2)^2+7A^2B^2+50B^4)+3B^6 .
$$
The real expression vanishes only at the origin. By compactness on the unit circle $-f\gg (u^2+v^2)^3$. Summing the lattice bound $O((X/|c|^3)^{1/3})$ over $1\le |c|\ll X^{1/3}$ gives the stated count.

For $p\nmid30$ a prime admitting a primitive residue root of $f$ must split completely in $\mathbf Q(\zeta_3,\sqrt[3]{3})$, and the converse holds. Indeed at a nonzero root $uv$ is a unit. Put $r=u/v$ and $a=-(r^2-r+1)/(2r)$ in the residue field. Then $a^3=3$ and $r^2+(2a-1)r+1=0$. Its discriminant satisfies
$$
 3((2a-1)^2-4)=-(2a^2-3)^2 .
$$
For $p\nmid 15$ the last factor is nonzero, since $a^3=3$ and $2a^2=3$ would imply $15=0$ by an integral Bézout identity. The existence of $r$ therefore makes $-3$ a square. Conversely a cube root of $3$ and a square root of $-3$ produce a root $r$ of this quadratic and hence of the sextic. For these good primes the two elementary residue conditions say exactly that $X^3-3$ splits completely. At seven neither the sextic nor $2u^3+v^3$ has a primitive residue root, as checked in Lean. Dividing any common integral factor of the parameters out of the homogeneous cubic or sextic now gives the stated obstruction at $v_7(n)=1,2$.
