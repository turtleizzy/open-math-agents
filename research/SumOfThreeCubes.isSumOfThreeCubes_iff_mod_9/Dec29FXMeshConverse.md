# A sharp converse at exponent \(4/3\) using few prime factors

Put \(F(T)=T_1^3+T_2^3+T_3^3\), \(G(T)=(T_1^2,T_2^2,T_3^2)\),
\([v,T]=v\cdot G(T)\) and use maximum norms. Write \(\omega(q)\) for
the number of distinct prime factors. A family \(T(q)\in\mathbb Z^3\)
at a set of positive moduli is **compatible** if
\[
 \gcd(q,r)\mid T(q)-T(r),\qquad q^2\mid F(T(q))-n .
\]
For a family at all positive moduli the first condition is equivalent
to compatibility under divisibility. In a sparse family it is a
pairwise condition, including between different scales.

## Statements

Let \(n\ne0\) be any integer, and fix any set \(S\) of 40,000 distinct
primes not dividing \(3n\). Write \(M=\max S\), and set
\[
                         c=\frac1{8|n|M^{12}} .
\]

**Theorem.** The following are equivalent.

1. Some \(X\in\mathbb Z^3\) has \(F(X)=n\).
2. There is a compatible family for all sufficiently large \(q\)
   with \(\omega(q)\le4\), satisfying \(\|T(q)\|\le c q^{4/3}\).

Even a sparse subset of these moduli suffices as specified below.
A constant family proves the easy implication. Together with
[Mesh](Dec29FXMesh.md) this identifies a distinction at the exponent
\(4/3\). At every admissible level there is a compatible family of
size \(O_n(q^{4/3})\) on every prescribed divisibility chain. That result
does not provide this small constant on the overlapping sets of moduli
used here. The theorem does not establish existence of the family in 2.

**Sparse version.** It suffices to use one compatible family on the
following union, subject to the same size bound.

* For some increasing sequence \(Q_j\to\infty\) with
  \(Q_{j+1}\le Q_j^2\), use all \(S\)-smooth \(q\) satisfying
  \(\omega(q)\le4\), \(Q_j/M^4\le q\le Q_j\), for all sufficiently
  large \(j\). For instance \(Q_j=2^{2^j}\) is allowed.
* For each prime \(p\) and positive integer \(H\), take arbitrarily
  large \(B=p^h\). For each such \(B\) use \(q=B L\) for all \(L\)
  supported on at most two primes of \(S\setminus\{p\}\), with
  \[
             H^3\sqrt B\le L\le M^2 H^3\sqrt B .
  \]
  The choices of \(h\) may depend on \(p,H\).

**Vanishing ratio.** For the second bullet only, if the bound is
\(o(q^{4/3})\) as \(h\to\infty\) for each fixed \(p\), one can use
just \(H=1\). The proof in that case shows, for noncube \(n\), that
all the local limits at all primes coincide with one integer solution.

In fact the first bullet alone already forces at least 4,405 distinct
primes of \(S\) to have the same rational limit when \(n\) is a noncube.
A local limit \(U_p\in\mathbb Z_p^3\) is uniquely determined when
\(v_p(q)\) is unbounded, by pairwise compatibility. Then
\(F(U_p)=n\) and \(U_p\equiv T(q)\pmod{p^{v_p(q)}}\).
Each prime of \(S\) occurs to unbounded order already in the first
bullet, by taking the largest power not exceeding \(Q_j\).

## An elementary overlap lemma

Write \(\Delta_I\) for the face on a nonempty subset \(I\) of the
vertices of a simplex on \(d\) vertices. Subdivide its 3-skeleton
compatibly on common faces. Suppose to every nonempty small simplex
\(\sigma\) we assign an affine subspace \(A(\sigma)\) of dimension
at most two, respecting inclusion. Then one subspace occurs as
\(A(\sigma_i)\) on at least
\[
                          r=\lceil d/9\rceil
\]
pairwise disjoint original faces \(\Delta_{I_i}\) with \(|I_i|\le3\).
Here \(\sigma_i\subseteq\Delta_{I_i}\). The bound three on the
support concerns the resulting faces. The hypothesis uses the
subdivision through dimension three, hence up to four vertices.

We give the chain proof. Use coefficients in \(\mathbb F_2\).
Take the complex \(K\) whose vertices are the labels, with simplices
the strictly increasing chains. It has dimension at most two. On a
further barycentric subdivision the label map is simplicial to \(K\).
Let \(f_k(I)\) be the sum of the images of all small \(k\)-simplices
subdividing the original \(k\)-face \(I\). Collapsed images count as
zero. Thus \(f_3=0\), \(f_0(i)\) is one vertex and
\[
                     \partial f_k(I)=\sum_{i\in I}f_{k-1}(I-\{i\}).
\]
Interior faces occur twice in the subdivision. For a collapsed
simplex the possible noncollapsed faces occur in identical pairs.
These facts prove the identity.

Suppose the conclusion fails. For each vertex \(a\) of \(K\),
choose a maximal disjoint collection of original faces of size at
most three where label \(a\) occurs. Their union \(S_a\) has at most
\(3(r-1)\) elements and hits every such face. Thus a simplex with
nonzero coefficient in \(f_k(I)\), \(0\le k\le2\), has
\(I\cap S_a\ne\varnothing\) for each of its vertices \(a\).

For each triangle \(\tau\) of \(K\) choose \(s_\tau\) outside the
three associated sets, possible since \(9(r-1)<d\).
Define a 2-chain \(b(i,j)\) by taking its coefficient at \(\tau\)
to be the coefficient of \(\tau\) in \(f_2(s_\tau,i,j)\).
Chains on repeated indices are zero. The boundary identity at a
tetrahedron and \(f_3=0\) imply
\[
                    b(i,j)+b(i,k)+b(j,k)=f_2(i,j,k).
\]
When the chosen index is one of \(i,j,k\), the identity in that
coefficient is immediate. A surviving triangle in \(b(i,j)\) has
\(\{i,j\}\cap S_a\ne\varnothing\) at each of its three vertices.

Consequently \(g(i,j)=f_1(i,j)+\partial b(i,j)\) has zero sum around
each triangle of indices, and each surviving edge has the two
corresponding hitting properties. For each edge \(e\) choose \(s_e\)
outside the two associated sets. Define the 1-chain \(h(i)\) by
taking its coefficient at \(e\) from \(g(s_e,i)\). Then
\(h(i)+h(j)=g(i,j)\), and \(i\in S_a\) at each endpoint of a
surviving edge in \(h(i)\). Thus \(f_0(i)+\partial h(i)\) is a
constant 0-chain. Its coefficient at \(a\) vanishes by choosing
\(i\notin S_a\). This contradicts its augmentation one.

## Applying the lemma at one scale

Fix a subset \(S'\subseteq S\) with \(d\ge100\) primes. Write \(Q=Q_j\)
large and assign the vertices of a simplex to \(S'\). A point
\(t=(t_p)\) has nonnegative entries summing to one. Set
\[
            q(t)=\prod_{p\in S'}p^{\lfloor t_p\log Q/\log p\rfloor}.
\]
Subdivide the 3-skeleton so that the variation of any coordinate on a
small simplex is at most \(\log 2/\log Q\). For example repeated
barycentric subdivision works since each step multiplies the maximum
diameter by at most \(3/4\) in dimensions at most three. This bound
follows by comparing the barycenters of two nested nonempty faces.

For a small simplex label it by the rational affine span of the values
\(T(q(t))\) at its vertices. Every modulus is between \(Q/M^4\) and
\(Q\) and has support of size at most four. Within one small simplex
all exponents at any prime differ by at most one, so the common gcd
\(q_0\) is at least \(Q/M^8\). Subtract a base value \(T_0\) and
divide all differences by \(q_0\), obtaining integral vectors \(v\)
satisfying
\[
               \|v\|\le 2c M^8 Q^{1/3},\qquad q_0\mid [v,T_0].
\]
The divisibility follows by expanding \(F(T_0+q_0v)-F(T_0)\) and
using \((q_0,3)=1\). For three such vectors \(q_0\) divides the
determinant times every squared coordinate of \(T_0\), hence also
times \(F(T_0)\). Since \((q_0,n)=1\), it divides the determinant.
Its absolute value is at most \(48c^3 M^{24}Q<Q/M^8\). Therefore the
label has dimension at most two. The overlap lemma supplies a common
affine space on \(r=\lceil d/9\rceil\) disjoint faces of size at most
three.

For each occurrence choose the gcd \(q_i\) of the moduli of that
small simplex and one base value \(T_i\) there. The \(q_i\) are
pairwise coprime, each with at most three prime factors,
\(q_i\gg Q\), \(q_i^2\mid F(T_i)-n\). The directions at that
occurrence, divided by \(q_i\), have size \(O(Q^{1/3})\), annihilate
\(G(T_i)\) modulo \(q_i\) and span the direction space of the common
label. Constants hereafter can depend on \(S,n\).

## A common rational approximation to the squares

We claim that for all sufficiently large scales there is a rational
triple \(R\) with a common numerator vector and denominator bounded in
absolute value by \(Q^{11}\), such that at least
\(\lceil d/9\rceil-40\) distinct primes \(p\) of \(S'\) satisfy
\[
             R\in\mathbb Z_p^3,\qquad
             R\equiv G(U_p)\pmod{p^{k_p}},\qquad p^{k_p}\ge Q^{1/13}.
                                                                    \tag{1}
\]
We may assume \(n\) is not a cube. The claim is uniform over the
finitely many choices of \(S'\).

**Point.** All \(T_i\) agree. Take their common squares and for each
\(i\) the largest prime power dividing \(q_i\), at least
\(q_i^{1/3}\).

**Plane.** Let \(N\) be its primitive integer normal, \(W=N\cdot T_i\).
At the \(i\)-th occurrence choose independent directions \(v,w\)
after division by \(q_i\). Write \(v\times w=d_i N\), so
\[
   1\le |d_i|\ll Q^{2/3},\qquad \|N\|\ll Q^{2/3},
   \qquad |W|\ll Q^2 .
\]
For \(m_i=q_i/\gcd(q_i,d_i)\gg Q^{1/3}\), one has
\(N\times G(T_i)\equiv0\pmod{m_i}\). Contracting with \(T_i\) gives
\[
                           W G(T_i)\equiv nN\pmod{m_i}.
\]
Primitivity and \((m_i,n)=1\) give \((W,m_i)=1\), so \(W\ne0\).
Take \(R=nN/W\) and for each \(i\) the largest prime power in \(m_i\),
at least \(m_i^{1/3}\).

**Line.** Take its primitive integer direction \(V\), and fix one
base value \(T_*\) on it. Write \(T_i=T_*+\lambda_i V\) with integer
\(\lambda_i\). A nonzero direction at occurrence \(i\) is \(h_i V\)
with \(1\le |h_i|\ll Q^{1/3}\), \(\|V\|\ll Q^{1/3}\). Set
\[
  P(t)=F(T_*+tV)-n=a t^3+3b t^2+3e t+f,\qquad
  L(t)=a t^2+2bt+e.
\]
The respective coefficient bounds are \(O(Q),O(Q^2),O(Q^3),O(Q^4)\).
With \(m_i=q_i/\gcd(q_i,h_i)\gg Q^{2/3}\) we have
\(m_i\mid L(\lambda_i)\) and \(q_i^2\mid P(\lambda_i)\).
Choose \(p_i^{k_i}\mid m_i\) largest, so \(p_i^{k_i}\gg Q^{2/9}\).
The primes are distinct.

Put \(D=2(b^2-ae)\), \(E=af-be\). The identity
\[
                 aP(t)-(at+b)L(t)=E-Dt
\]
gives \(D\lambda_i\equiv E\bmod m_i\).
If \(D\ne0\), set \(Y=T_*+(E/D)V\), \(R=G(Y)\).
Here \(|D|\ll Q^4\), \(|E|\ll Q^5\), \(\|D Y\|\ll Q^{16/3}\).
Discard the primes with \(p_i^{v_{p_i}(D)}>Q^{1/9}\), fewer than 40
for large \(Q\). At every other prime, after cancelling the part of
\(D\) supported there, \(Y\) is integral and agrees with \(U_{p_i}\)
to prime-power precision \(\gg Q^{1/9}\). Squaring preserves that
precision.

If \(D=0\) but \(a\ne0\), use \(Y=T_*-(b/a)V\), \(R=G(Y)\).
Now \((a\lambda_i+b)^2=aL(\lambda_i)\) is divisible by \(m_i\).
Before cancellation the precision at \(p_i\) for \(aY-aT_i\) is at
least \(p_i^{\lceil k_i/2\rceil}\gg Q^{1/9}\). Discard the primes
with \(p_i^{v_{p_i}(a)}>Q^{1/36}\), again fewer than 40. The remaining
precision is \(\gg Q^{1/12}\). In both cases common numerators and
denominator for the squared coordinates are bounded by \(Q^{11}\)
for large \(Q\).

If \(D=a=0\), then \(b=0\). Since every \(m_i\mid e\), the pairwise
coprimality and sizes imply \(e=0\). Then every \(q_i^2\mid f\),
so \(f=0\). This would give a line \(T_*+t V\) of constant level
\(n\) through a rational point, impossible for noncube \(n\) as
explained below. This proves (1).

## Comparing scales

Choose the starting index \(j_0\) sufficiently large for the preceding
estimates and \(Q_j^{450/13}>2Q_j^{33}\) whenever \(j\ge j_0\).
At any scale \(Q_k\), \(k\ge j_0\), apply (1) to all 40,000 primes.
Obtain \(R\) with (1) at some fixed set \(S_*\) of 4,405 primes.

We can reduce its height bound to \(Q_{j_0}^{11}\). Suppose we have
already reduced it to \(Q_{i+1}^{11}\) with \(j_0\le i<k\).
Apply (1) at scale \(Q_i\) to the same \(S_*\). This gives \(R'\)
of height at most \(Q_i^{11}\) agreeing with the local squares to
precision at least \(Q_i^{1/13}\) at 450 or more of those primes.
At each such prime \(R\) agrees with \(R'\) to this precision.
After clearing their common denominators each coordinate difference
is an integer of absolute value at most
\(2Q_{i+1}^{11}Q_i^{11}\le2Q_i^{33}\). It is divisible by the product
of the 450 prime powers, hence zero. This proves the reduction step,
and preserves all the original approximations at \(Q_k\).

There are only finitely many triples of the resulting bounded height,
and finitely many choices of \(S_*\). Along an infinite subsequence
both are constant, so \(G(U_p)=R\) exactly at all 4,405 primes in
that set.

Two elementary facts about the noncube level will be used.

* If a triple over an extension of \(\mathbb Q\) has rational squares
  and sum of cubes \(n\), then its entries are rational. Indeed the
  finite field extension generated by the entries is Galois, being
  generated by square roots. A nonidentity automorphism flips a
  nonempty subset of the nonzero entries. Their cubes would sum to
  zero. This requires at least two entries and leaves \(n\) as the
  cube of one entry. That entry is rational by division of its cube
  by its square. The same argument on sign changes proves uniqueness
  with prescribed squares.
* No affine line over any extension can have constant level \(n\)
  through a rational point \(P\). In the polynomial identity
  \(\sum (P_i s+v_i t)^3-ns^3=0\), group nonzero linear forms up to
  proportionality. Cubes of at most four pairwise nonproportional
  binary linear forms are linearly independent in characteristic
  zero, by the Vandermonde determinant after a change of coordinates.
  Each group must cancel. A nonzero direction would require at least
  two forms not proportional to \(s\), leaving a single rational
  entry with cube \(n\).

The first fact supplies one rational point \(P=A/D\) with \(F(P)=n\)
and \(U_p=P\) on \(S_*\). Use \(D>0\) and
\(\gcd(A_1,A_2,A_3,D)=1\), so every prime of \(S_*\) is coprime to
\(D\). This proves the assertion using just the first bullet.

## Removing a denominator

Write \(A=d a\) with \(a\) primitive, \(d>0\). Set
\(H=\|a\|\), \(N=G(a)\), so \(N\) is primitive of norm \(H^2\).
Suppose \(p\mid D\). Take arbitrarily large \(B=p^h\) from the
second bullet and put \(R_0=H^3\sqrt B\). Choose six distinct primes
\(g_i\) of \(S_*\), and let \(L_i\) be the least power of \(g_i\)
at least \(R_0\).

Connect each \(L_i\) to \(L_1\) by a sequence of integers \(L\) in
\([R_0,M^2R_0]\), supported on \(g_i,g_1\), where adjacent entries
differ by a factor \(g_i\) or \(g_1\). Starting at \(L_1\), multiply
by \(g_i\) one factor at a time up to the target exponent. After
each multiplication strip off factors of \(g_1\) as long as the
result stays at least \(R_0\). Before any multiplication the size
is below \(M R_0\), and after the last stripping the result is \(L_i\).

At an edge let \(q=B L\) denote the smaller modulus and \(gq\) the
larger. For \(v=(T(gq)-T(q))/q\) we have
\[
           \|v\|\le 2 c M^2 H\sqrt B,\qquad q\mid3[v,T(q)].
\]
The size follows from \(q\le M^2H^3B^{3/2}\) and \(g\le M\).
Since \(T(q)\equiv P\bmod L\) and \((L,3dD)=1\), we get
\(L\mid [v,a]\). But \(|[v,a]|\le 6cM^2 R_0<R_0\), so
\(v\cdot N=0\) exactly. Thus \(N\cdot T(q)\) is constant on the
whole connected set. The integer
\[
                         N\cdot (D T(q)-A)
\]
is divisible by each \(L_i\). Its absolute value is \(O(B^2)\) for
fixed \(P,S\), whereas \(\prod_i L_i\ge R_0^6\).
It vanishes for all large \(B\), proving
\[
                       d^2 N\cdot T(q)=nD^2 .                         \tag{2}
\]

Fix \(T=T(BL_1)\). Every edge direction satisfies
\(B\mid3[v,T]\) by compatibility. If two directions \(v,w\) anywhere
are independent, \(v\times w=lN\) with
\[
                          0<|l|\le8c^2M^4 B .
\]
Taking the cross product with \(G(T)\) gives
\(B\mid3l N\times G(T)\). Taking another cross product with \(T\),
multiplying by \(d^2\) and using (2) and \(F(T)\equiv n\bmod B\) gives
\[
                  B\mid 3l n\big(d^2N-D^2G(T)\big)
\]
coordinatewise. Some coordinate in parentheses is a unit at \(p\),
since \(N\) is primitive, \(p\mid D\) and \(p\nmid d\). Hence
\(B\mid3ln\), contradicting \(24|n|c^2 M^4<1\).

If every edge direction is zero, all the values \(T(q)\) coincide
and \(D T-A\) itself vanishes by the same six-modulus argument.
Otherwise all directions are parallel to one primitive \(w\) of
size \(O(\sqrt B)\). The vector \(w\times (D T(q)-A)\) is independent
of \(q\) and divisible by every \(L_i\). The vector has size \(O(B^{5/2})\), while the
product is at least \(R_0^6\), so it vanishes. Thus \(D T-A\) is
an integer multiple of \(w\).

For a nonzero direction \(v=l w\) we have \(0<|l|\ll\sqrt B\)
and \(B\mid3l[w,T]\). Hence \(B\mid3l[DT-A,T]\), which implies
\[
                    B\mid3l(Dn-[A,U_p])
\]
in \(\mathbb Z_p\). Along unbounded \(B\) this forces
\([P,U_p]=n\), since \(B/p^{v_p(3l)}\to\infty\).
Equation (2) also gives \([U_p,P]=n\) by compatibility and passage
to the limit. Both points have level \(n\). The two equations imply
that the line \(P+t(U_p-P)\) has constant level, by cubic expansion.
The no-line fact above gives \(U_p=P\), impossible since \(p\mid D\).
This excludes every prime divisor of \(D\), proving the theorem.

## The variant with a vanishing ratio

Here take an arbitrary prime \(p\) and six primes of \(S_*\) different
from it. Use the same connected sets with \(R_0=\sqrt B\), ignoring
the fixed height of \(a\). Now every direction has size \(o(\sqrt B)\),
so again \(L\mid [v,a]\) implies equality to zero. The six-modulus
arguments give (2), hence \([U_p,P]=n\). If independent directions
occur for unbounded \(B\), then \(B\mid3l N\times G(U_p)\) with
\(0<|l|=o(B)\). This gives \(N\times G(U_p)=0\) exactly. Thus
\(G(U_p)=\lambda G(P)\), and
\(n=F(U_p)=\lambda[U_p,P]\) forces \(\lambda=1\). Uniqueness with
prescribed squares gives \(U_p=P\). Otherwise the parallel-direction
argument gives the same result. This holds for every \(p\).

## Verification scope

The [Lean criterion](Dec29FXMeshConverse.lean), in namespace
`ThreeCubesResearch.MeshSharp`, proves the equivalence when the family
is defined at **every positive modulus**, compatibility is required
under divisibility, and the size bound is required at every sufficiently
large modulus. In `criterion` any set of at least 40,000 allowed primes
and any positive integer upper bound \(M\) on those primes work.
[Family](Dec29FXMeshFamily.lean) encodes the bound by cubing it in
\(\mathbb Z\). The theorem `all_constants` removes the choice of primes,
including for \(n=0\), by quantifying over positive integer factors
\(C\) in \((C\|T(q)\|)^3\le q^4\). Separate families are allowed for
different \(C\).

The proof in Lean includes the [chain overlap](Dec29FXMeshFlags.lean),
[rounded exponents](Dec29FXMeshWeights.lean), [local determinant
estimate](Dec29FXMeshLocal.lean), [affine labels](Dec29FXMeshCharts.lean),
[linear and planar cases](Dec29FXMeshLineHeight.lean),
[extraction](Dec29FXMeshWinner.lean), [comparison of scales](Dec29FXMeshCompress.lean),
[recovery from common squares](Dec29FXMeshRadical.lean), and
[removal of denominators](Dec29FXMeshRemove.lean). It takes
\(Q=t^{234}\) at every large positive integer \(t\). The finite
power estimates use slightly different integer bounds. The only
reported axioms for the conclusions are `propext`, `Classical.choice` and `Quot.sound`.

The restriction to \(\omega(q)\le4\), the sparse version, and the
coincidence of all local limits for a vanishing ratio are paper
arguments. No version here yields a compatible family at the stated
bound for arbitrary admissible \(n\).
