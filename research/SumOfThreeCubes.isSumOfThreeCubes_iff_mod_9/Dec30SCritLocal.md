# A single tower and fixed multipliers

This paper argument uses the homogeneous and affine estimates of
[Thin](Dec30SCritThin.md) and the invariant probability obstruction
of [Joint](Dec30SCritJoint.md). There is no Lean verification of
the combined result. The elementary linear algebra following the
local alternative uses just one prime tower.

Take **any** row at a fixed nonzero signed level \(n\), whether
represented or unrepresented. Use the notation of
[Cross](Dec30SCritCross.md#statement), including the primitive
gradient lines and normalized Euclidean minimum \(\lambda\).
For a prime \(p\), one has the implication
\[
  \inf_{e\ge1}\lambda(p^e)>0\quad\Longrightarrow\quad
      \sup_{m\ge1}\limsup_{e\to\infty}
           \frac{M(p^e m)}{(p^e m)^{4/3}}=\infty .                \tag{1}
\]
In (1) the multiplier is held fixed in each limit. For example,
[the jet construction](Dec30SCritJet.md#returning-to-integer-triples)
has \(\inf_e\lambda(p^e)>0\) by its (15) at \(G=1\). Thus
although it has critical height at every fixed multiplier of
its exceptional prime tower, the eventual critical constants
must be unbounded in that multiplier.

There are quantitative variants. Let \(A=10^{22}\).
If the critical bound \(M(p^e m)\ll(p^e m)^{4/3}\) holds
uniformly in the indicated range for large \(e\), then
\[
\begin{array}{c|c}
 \text{range of }m & \text{necessary conclusion}\\ \hline
  1\le m\le e^\delta\quad(\delta>0) &
   \displaystyle\liminf_{e\to\infty}e^{\delta/(4A)}\lambda(p^e)=0\\[3pt]
  1\le m\le p^{\delta e}\quad(0<\delta\le1) &
   \displaystyle\liminf_{e\to\infty}p^{\delta e/(20A)}\lambda(p^e)=0 .
\end{array}                                                       \tag{2}
\]
Here \(e\) always denotes the integer exponent of \(p\).
These implications do not impose any bound at other towers.

## A local alternative independent of the base size

Write \(D_n=3|n|\). For any modulus \(B\) define
\[
 \mathcal C(B)=\{X\in\mathbb Z^3:X\equiv U\bmod B,\quad
                                             F(X)\equiv n\bmod B^2\}.
\]
Write \(X_B\) for a minimum representative. Use column vectors
for points and identify normals with their transposes when needed.
Put \(C_0=10^9\).

Fix \(C>0\). Take \(B=p^e\), \(e\ge1\), and a real parameter
\(Y\) sufficiently large in terms of \(n,C\) only. Let
\(\mathcal P\) be all primes at most \(Y\) other than \(p\),
and \(J=\#\mathcal P\). Suppose
\[
                  M(Bm)\le C (Bm)^{4/3}\qquad(1\le m\le Y^{C_0}).
                                                                    \tag{3}
\]
Then at least one of the following conclusions holds.

* There is a nonzero \(w\in D_n L(B)\) and \(a\in\mathbb Z\)
  satisfying
  \[
   \begin{gathered}
    \|w\|\le B^{2/3}Y^{C_0},\qquad |a|\le B^2 Y^{C_0},\qquad
    a\equiv w\cdot X_B\bmod B^2,\\
           a\equiv w\cdot U_\ell\bmod\ell
                                      \quad(\ell\in\mathcal P).
   \end{gathered}                                                    \tag{4}
  \]
* There is \(Z\in\mathcal C(B)\) with
  \[
      \|Z\|_\infty\le B^{4/3}Y^{C_0},\qquad
      Z\equiv U_\ell\bmod\ell
                             \quad\text{for at least }0.9J
                                      \text{ primes of }\mathcal P.
                                                                    \tag{5}
  \]

In particular there is no relation required between \(Y\) and
\(\log B\). The key is to use a pair of primes to start the
affine estimate, even if actual integral solutions exist.

### Two primes avoiding the large match sets

Use the single stage of
[Thin](Dec30SCritThin.md#the-other-multipliers) with \(k=1\),
\(\epsilon=1/4\), and \(Y\) in place of the parameter \(t\).
Take the support \(\mathcal D_1\) there and include \(1\) as
an additional allowed value. Write \(d\) for a multiplier from
this support, so \(d\le Y^{10^8}\).

If \(\lambda(Bd)\le Y^{-100}\) for any such \(d\), take a shortest
\(v\in L(Bd)\), \(w=D_n v\) and \(a=w\cdot X_{Bd}\). By
[Cross, (3)](Dec30SCritCross.md#basic-comparisons), the pairing
with \(X_{Bd\ell}\) agrees modulo \((Bd)^2\) for every
\(\ell\in\mathcal P\). Its absolute value and \(|a|\) are both
\(O_{n,C}((Bd)^2 Y^{-100+4/3})\), hence equality holds. The
same congruence at \(B\) gives (4), with the size bounds from
the cost of \(d\).

Assume now that \(\lambda(Bd)>Y^{-100}\) throughout, including
\(d=1\). Consider all labels \(Z\in\mathcal C(B)\) within the
size bound of (5), with sets of matches
\[
      S_Z=\{\ell\in\mathcal P: Z\equiv U_\ell\bmod\ell\}.
\]
Any two different labels have at most \(O_n(\log Y)\) common
matches. In fact, let \(E\) be a row basis matrix of \(L(B)\)
and
\[
              N_B=B^2 E^{-1}\mathbb Z^3 .
\]
By [Cross, (3)](Dec30SCritCross.md#basic-comparisons),
\(D_n(Z-Z')\in N_B\), since the Taylor proof applies to any two
hits. The minimum of \(N_B\) is \(\gg B^{4/3}Y^{-200}\) by
the dual bound of [Tail](Dec30SCritTail.md), and \(N_B\) has
index \(B^4\) in \(\mathbb Z^3\) since \(|\det E|=B^2\).
All common matches are coprime to \(B\), so their product divides
the difference also in \(N_B\) after multiplication by \(D_n\).
This proves the count.

Call a match set large if \(\# S_Z\ge Y^{-1/8}J\).
Their total size is at most \((1+o(1))J\).
Indeed for \(l\) large sets of total size \(S\), Cauchy–Schwarz
on the prime degrees gives
\[
     S^2/J\le S+O_n(l^2\log Y),\qquad l\le Y^{1/8}S/J.
\]
Here \(J\gg Y/\log Y\) by [BAInert](Dec30BAInert.md#dyadic-intervals),
so the error is \(o(S^2/J)\) when \(S>0\).

If (5) fails, the proportion of ordered pairs of primes in
\(\mathcal P^2\) lying together in any one large match set is
at most
\[
                    \sum_{\rm large}(\#S_Z/J)^2\le 0.9+o(1).
\]
Select a uniform pair \((\ell_1,\ell_2)\) outside that union,
independently of the sampled \(d\). For every fixed label among
those considered, the probability of matching both primes is
\(O(Y^{-1/4})\), and is zero for a large match set.

### Starting the iteration

On \(q=Bd\ell_1\ell_2\), and at its parent \(Bd\), both first
gaps are at most \(K/10\) where \(K=10^4\log Y\), by inclusion
and the lower bound on \(\lambda(Bd)\). A label at \(q\) of size
at most \(\exp(-K)q^{4/3}\) has normalized size at the parent
at most \(\exp(-K)Y^{8/3}\). By the difference-lattice bound of
[WeakTail](Dec30SCritWeakTail.md), there is at most one label
of that size at the parent. It belongs to the labels of (5)
by the cost of \(d\). Consequently
\[
          \Pr(M(q)\le\exp(-K)q^{4/3})\ll Y^{-1/4}
\]
uniformly at all intermediate layer sizes. This supplies the
initial estimate (8) of
[Thin](Dec30SCritThin.md#passing-from-a-large-threshold-to-a-smaller-one)
with, for example, rate \(10^{-6}\), with zero homogeneous tail
at \(K\). Both the frozen-variable argument in the sparse layers
and the fair-bit iteration there apply unchanged. The law of
\(u\) gives all-prime invariance as before, and \(q\to\infty\)
uniformly at the central sizes by the growing sparse products.
The critical bound (3) holds at every sampled modulus. Along
any sequence of failures of both (4) and (5) with \(Y\to\infty\),
the same limit argument therefore contradicts Joint. This proves
the local alternative.

## Three offsets with a lower bound on the tower

Put \(C_1=C_0,\ C_2=10^4 C_1,\ C_3=10^4 C_2,\ C_4=10^4 C_3\).
Suppose \(Y\) is sufficiently large and \(p\le Y\).
For \(B=p^e\) assume
\[
 \begin{gathered}
       \lambda(Bp^j)\ge Y^{-1}\qquad(0\le j\le A\log_pY),\\
       M(Bp^jm)\le C(Bp^jm)^{4/3}
                      \qquad(0\le j\le A\log_pY,\quad 1\le m\le Y^A).
 \end{gathered}                                                     \tag{6}
\]
We claim there is a rational \(Q\) and a positive integer
\(D\le Y^{C_4}\) satisfying
\[
 \begin{gathered}
     D(Q-X_B)\in N_B,\qquad
         \|Q\|_\infty\le B^{4/3}Y^{C_4},\\
     Q\equiv U_\ell\bmod\ell\quad\text{at at least }0.9J
                       \text{ primes of }\mathcal P .            \tag{7}
 \end{gathered}
\]
In a congruence for rationals all coordinates are required to
be integral at the indicated prime.

Apply the local alternative at the three offsets
\[
            j_1=0,\qquad j_i=\lceil C_i\log_p Y\rceil
                                               \quad(i=2,3).
\]
If (5) holds at any one, take \(Q=Z\) and \(D=D_n\), giving
(7) by descent and Taylor expansion. Otherwise there are three
observations (4). We show their normals are independent.

Choose a basis matrix \(E\) of \(L(B)\) with
\[
          \|E\|\le B^{2/3}Y^3,\qquad
          \|E^{-1}\|\le B^{-2/3}Y^7.
\]
Indeed in the unimodular normalization the first minimum is at
least \(Y^{-1}\), so the last is \(O(Y^2)\) by the product
bound. A basis of length \(O(Y^2)\) follows by choosing a
shortest primitive vector, projecting off it, and repeating
with nearest-multiple reduction on lifting. The inverse estimate
also follows by minors. Write the normals as \(w_i=E^{\mathsf T}c_i\).
For a primitive \(P\in\mathbb Z_p^3\), independent of \(j\), one
has
\[
  E^{\mathsf T}c\in L(Bp^j)
          \quad\Longleftrightarrow\quad
            c\equiv mP\bmod p^j\text{ for some }m\in\mathbb Z_p
                         \qquad(c\in\mathbb Z^3).
\]
Indeed locally \(L(B)\) is generated by the primitive gradient
and \(p^e\mathbb Z_p^3\). Use the coordinates \(P\) of that
gradient in this basis. At exponent \(e+j\) the local lattice
is generated by the same gradient and \(p^j L(B)\).
We also have
\[
       \|c_i\|\le p^{2j_i/3}Y^{C_0+7}\le Y^{3C_i}.                \tag{8}
\]

Suppose for \(i=2\) or \(3\) that \(c_i\) belongs to the span
\(V\) of the preceding independent vectors. Put \(r=i-1\)
and \(j=j_i\). The primitive lattice
\(V_{\mathbb Z}=V\cap\mathbb Z^3\) has covolume
at most \(Y^{7C_{i-1}}\) by (8) on the earlier vectors.
For the congruence \(c_i\equiv mP\bmod p^j\), (8) gives
\(\nu_p(m)<3j/4\), since otherwise \(c_i\ne0\) would have
length at least \(p^{3j/4}\). Divide the congruence by
\(p^{\nu_p(m)}\) and put \(b=\lfloor j/4\rfloor\).
Thus \(V_{\mathbb Z}\bmod p^b\) contains the entire line
through \(P\bmod p^b\). Requiring a vector of \(V_{\mathbb Z}\)
to be on this line costs index at most \(p^{b(r-1)}\), by
primitivity of the sublattice. In rank one or two there is
therefore a nonzero such vector of length
\[
                        O(Y^{7C_{i-1}}p^{b/2}).
\]
Apply \(E^{\mathsf T}\) to get
\(\lambda(Bp^b)\ll Y^{7C_{i-1}+3}p^{-b/6}<Y^{-1}\),
contradicting (6). This proves independence.

For each scalar \(a_i\) put
\[
                  b_i=(a_i-w_i\cdot X_B)/B^2.
\]
It is integral by (4) and Taylor expansion at \(B\), since
\(w_i\in D_n L(B)\). The size bounds give \(|b_i|\le Y^{4C_3}\).
Solve \(c_i\cdot y=b_i\) over \(\mathbb Q\) and set
\(Q=X_B+B^2 E^{-1} y\). By the nonzero determinant \(D\) in
absolute value of the \(c_i\), one has \(D y\in\mathbb Z^3\)
and \(D,\|y\|\le Y^{20C_3}\), by (8) and minors.
Thus \(w_i\cdot Q=a_i\) and the size bounds in (7) hold.
The determinant of the \(w_i\) has absolute value \(B^2D\).
At every prime of \(\mathcal P\) away from \(D\) the equations
(4) give the congruence in (7), losing \(O(\log Y)\) primes only.
This proves (7).

## Equality at neighboring parameters

Use integer \(Y\). For fixed \(p\), consider two instances of
(6) where the pairs \((e,Y)\) are equal or differ by one in
one coordinate. Their points (7) coincide. To see this let
\(B=p^e\) use the smaller exponent and let \(Y\) be the smaller
cutoff. Write \(Q,Q'\) and \(D,D'\) for the two choices.
One has
\[
                       D_n DD'(Q-Q')\in N_B .
\]
Indeed \(N_{Bp}\subseteq N_B\) by \(p L(B)\subseteq L(Bp)\),
and \(D_n(X_{Bp}-X_B)\in N_B\) by Taylor expansion.
The displayed vector has norm \(O_n(B^{4/3}Y^{5C_4})\)
for large \(Y\), using \(p\le Y\).
It is divisible inside \(N_B\) by the product of all the common
matches, since the index of \(N_B\) has no prime factor other
than \(p\). There are at least \(0.7J\) common matches by (7),
since at most one new prime enters upon incrementing \(Y\).
Their product exceeds every fixed power of \(Y\) eventually.
The minimum of \(N_B\) is \(\gg B^{4/3}Y^{-2}\) by (6) and
duality. Thus the vector is zero.

Consequently (6) cannot hold for all large \(e\) on nonempty
integer intervals \([L_e,H_e]\) of sufficiently large \(Y\ge p\)
with consecutive intervals overlapping and
\[
                         C_4\log L_e\le e\log(p)/2.               \tag{9}
\]
Indeed all the \(Q\)'s are a single rational point. One has
\(N_B\subseteq B\mathbb Z^3\), since \(B\mathbb Z^3\subseteq L(B)\).
Thus (7) at \(Y=L_e\) and (9) give \(U_p=Q\) on passing to the
limit. A fixed nonzero integral vector on the rational gradient
line then gives \(\lambda(p^e)\ll p^{-2e/3}\), impossible in (6)
at \(L_e\).

To prove (1), if the supremum is finite choose a larger \(C\)
and a sufficiently large **fixed** integer \(Y\) for the first
inequality of (6). There are only finitely many \(m\le Y^A\),
so for all large exponents the second inequality holds too.
Use the singleton intervals \(L_e=H_e=Y\).

For (2) suppose the indicated liminf is positive. In the first
case take all integers between \(e^{\delta/(2A)}\) and
\(2e^{\delta/(2A)}\). Here \(j=O_\delta(\log e)\) in (6).
The assumed lower bound for \(\lambda\) at exponent \(e+j\)
dominates \(Y^{-1}\), and \(Y^A\le e^\delta\) eventually.
In the second case take the integers between \(p^{ce}\) and
\(p^{2ce}\) with \(c=\delta/(10A)\).
Now \(j\le2Ace\le e/5\), so
\(\lambda(p^{e+j})\gg p^{-c(e+j)/2}\ge p^{-3ce/5}\) up to
a fixed positive factor, and \(Y^A\le p^{\delta e}\).
Both choices satisfy (9) and the overlap condition for all
large \(e\). This proves (2).
