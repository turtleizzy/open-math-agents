# A uniform tail bound from random squarefree multipliers

This paper argument gives tightness on large parts of the
[power windows](Dec30SCritPower.md#extension-to-arbitrary-extra-factors).
In particular it removes the escape alternative in the
[affine density argument](Dec29FXAffineRigid.md) for a class of
multiplicative averages.

## Statement for arbitrary congruence lines

Take a prime set \(\mathcal P\) containing all but finitely many primes,
and choose a primitive local line \(P_p\in\mathbb Z_p^3\) at each
of them. Primitive means at least one coordinate is a unit. At
positive moduli supported on these primes put
\[
 L(q)=\{v\in\mathbb Z^3:v\equiv tP_p\bmod p^e
                \text{ for each }p^e\Vert q\},\qquad
 \Lambda(q)=q^{-2/3}L(q).
\]
The scalar may vary with the prime. The normalized lattice is
unimodular, and its Euclidean dual is
\[
 \Lambda(q)^*=q^{-1/3}
     \{w\in\mathbb Z^3:w\cdot P_p=0\bmod p^e
                        \text{ for each }p^e\Vert q\}.
\]
Use Euclidean successive minima \(\lambda_i\), natural logarithms
and the two gap functions
\[
 g(A)=\log(\lambda_2(A)/\lambda_1(A)),\qquad
 G(q)=\max\{g(\Lambda(q)),g(\Lambda(q)^*)\}.
\]
For unimodular lattices in dimension three the elementary estimates
\[
 \begin{gathered}
 \lambda_1(A^*)\asymp\lambda_1(A)\lambda_2(A),\qquad
 g(A)=-2\log\lambda_1(A)+\log\lambda_1(A^*)+O(1),\\
 \max\{-\log\lambda_1(A),-\log\lambda_1(A^*)\}
       \le \max\{g(A),g(A^*)\}+O(1)
 \end{gathered}                                                       \tag{1}
\]
follow by taking cross products and using the two-dimensional
Minkowski bound in the orthogonal plane to a primitive dual vector.
For the latter step its intersection lattice has covolume the norm
of that vector. The last estimate follows by applying the middle
one to both lattices.

Let \(K\to\infty\), and let \(m\) be any starting modulus.
Form the random variable
\[
         q=m\prod_{p\in\mathcal P,\ p\le2\exp(\sqrt K)}
                         p^{X_p},\qquad
     \Pr(X_p=0)=\Pr(X_p=1)=1/2,
\]
with independent bits. The primes may already divide \(m\).

**Theorem.** If \(G(q)\le K\) at every vertex of this cube,
there is a fixed \(h_0\) such that
\[
                    \Pr(G(q)\ge h)\le e^{-h+C\sqrt h\log h}
                               \qquad(h\ge h_0).                    \tag{2}
\]
Here \(h_0\) can depend on the finite set of excluded primes.
The coefficient one in the main term is useful for counting
possible representatives in a bounded affine lattice ball.

## Motion of the two gaps

A rational line \(V\) has primitive generator \(v\in\mathbb Z^3\).
Put \(c_{V,p}=\min_{i,j}\nu_p(v_iP_{p,j}-v_jP_{p,i})\).
At \(p^e\Vert q\) the line lattice in the unnormalized problem
has local generator \(p^{\max(0,e-c_{V,p})}v\), up to a unit.
For the dual use its primitive generator \(w\) and
\(c^*_{V,p}=\nu_p(w\cdot P_p)\) instead. Allow infinite values.
Write \(e_p=\nu_p(m)\), and call a bit matching for a given line
if \(c_{V,p}>e_p\) in the primal case, or
\(c^*_{V,p}>e_p\) in the dual case. The classification depends
on the line and the starting modulus only.

At each stage choose the primal or dual lattice, and suppose its
gap is at least \(h>0\). Its shortest line \(V\) is unique.
Use this table for the three types of move on the selected bits.
\[
\begin{array}{c|ccc}
       &\text{weak shortening}&\text{strong shortening}
                                     &\text{opposite to strong}\\ \hline
 \text{primal}
 &1\to0\text{ nonmatching}&0\to1\text{ matching}
                                     &1\to0\text{ matching}\\
 \text{dual}
 &0\to1\text{ matching}&1\to0\text{ nonmatching}
                                     &0\to1\text{ nonmatching}
\end{array}
\]
Let \(D\) denote the product of the primes being flipped.

* A weak shortening reduces the length along \(V\) by the factor
  \(D^{1/3}\), by the local generator formulas. By (1),
  \(G(q')\ge (\log D)/3-O(1)\) at the new vertex. Here the old
  shortest vector has bounded norm by Minkowski.
* A strong shortening raises the gap of the selected lattice by
  at least \(\log D-O(1)\).
* In the opposite direction, if \(\log D<h\), the shortest line
  remains uniquely \(V\).

For the second claim let \(A,A'\) be the selected normalized
lattices before and after the strong move. Then
\[
         D^{1/3}A\subset A'\subset D^{-2/3}A
\]
by the definitions, in both cases. The line lattice in \(A'\)
is exactly the old one divided by \(D^{2/3}\). Consequently
\(A'=D^{1/3}A+\mathbb Z D^{-2/3}u\) for a shortest vector
\(u\) of \(A\), by comparing indices. Orthogonal projection
off its line therefore multiplies the projected lattice by
\(D^{1/3}\). The shortest nonzero projected length was at least
\(\lambda_2(A)-\lambda_1(A)/2\) by subtracting the nearest multiple
of \(u\). This proves the assertion, with loss at most \(\log 2\).
For the third claim, on reversing the inclusions the shortest
length along that line grows by \(D^{2/3}\), and every vector off
the line has length at least \(D^{-1/3}\lambda_2(A)\).

## One step in the tail estimate

Let \(h\) be sufficiently large, \(H=h^2\), \(s=\sqrt h\).
Use the \(d\asymp e^s/s\) primes in
\(\mathcal P\cap[e^s,2e^s]\), assuming these bits are available.
This prime count follows from the prime number theorem. Fix all
other coordinates arbitrarily for now, so we count in a \(d\)-cube.
Write \(F(x)\) for the fraction of vertices with \(G\ge x\).
Given \(1/8\le a\le1-10(\log h)/\sqrt h\),
put \(R=\lfloor d e^{-as}\rfloor\).
It exceeds \(h^8\) uniformly in the indicated range.

The fraction with fewer than \(d/4\) zero bits or fewer than \(d/4\)
one bits is at most \(2e^{-c d}\) by the elementary binomial bound.
For the remaining vertices with \(G\ge h\), first fix a choice of
primal or dual with gap at least \(h\). Each vertex uses the table
for its own shortest line.

1. If there are at least \(d/8\) weak shortening bits, choose
   \(t=\lceil 4H/s\rceil\) of them. The resulting vertex has
   \(G\ge H\). The number of outgoing choices is at least
   \(\binom{\lfloor d/8\rfloor}{t}\), and each receiving vertex
   admits at most \(\binom dt\) possible sources. Thus the fraction
   of starting vertices in this case is at most
   \(\exp(O(H/s)) F(H)\).
2. Otherwise at least \(d/8\) bits admit the move opposite to
   strong shortening. If at least \(R\) strong shortening bits also
   exist, choose \(t=\lceil (H-h+2)/s\rceil\) of the latter.
   Again \(G\ge H\) results. The fraction in this case is at most
   \[
          \frac{\binom dt}{\binom Rt} F(H)
             \le \exp(a(H-h)+O(H/s)) F(H).
   \]
3. In the remaining case, choose
   \(k=\lfloor(h-1)/(s+1)\rfloor\) bits opposite to strong
   shortening. Their product satisfies \(\log D<h\).
   Thus the image determines the same shortest line, and every
   reversed move uses strong shortening bits for this line.
   There are fewer than \(R+k\) of them at the image. The
   fraction of possible sources is at most
   \[
     \frac{\binom{R+k}{k}}{\binom{\lfloor d/8\rfloor}{k}}
              \le \exp(-ah+O(\sqrt h)).
   \]

Summing, including both choices of lattice, proves
\[
            F(h)\le
              e^{-a h+C\sqrt h}
                +e^{a(H-h)+C H/\sqrt h} F(H) .                       \tag{3}
\]
An absolute \(C\ge1\) suffices for all large \(h\).
The estimate is linear in the two fractions, hence is still valid
after averaging over every remaining bit. In particular the bits
at different stages of the argument do not have to be disjoint.

## Iteration and use in power windows

For fixed \(h_0\le h\le K\) start at \(h\) and square repeatedly
until the first value exceeding \(K\), where the tail is zero.
All earlier stages use available bits. Work back down, starting
with exponent one. In each application of (3), take a fixed
\(C_2\ge 10+2C\). If \(F(H)\le e^{-bH}\), use
\(a=b-C_2(\log h)/\sqrt h\). Then
\[
              F(h)\le\exp(-(b-2C_2(\log h)/\sqrt h)h).
\]
The total decrease of exponent is bounded by
\(2C_2\sum_{j\ge0}(2^j\log h)h^{-2^j/2}
   \ll (\log h)/\sqrt h\),
so \(a\) always lies in the stated range for sufficiently large
\(h_0\). This proves (2).

**Counting consequence.** Write \(N(A+y)\) for the number of
points of an arbitrary affine translate of \(A=\Lambda(q)^*\)
in the unit cube centered at zero, allowing also any fixed
enlargement of this cube. Then
\[
              N(A+y)\ll \exp(G(q)),\qquad
        \mathbb E\min(N(A+y),e^{2h})\le e^{O(\sqrt h\log h)}.         \tag{4}
\]
Indeed the differences with one fixed such point belong to a
bounded ball in \(A\). Let \(j\) be the dimension of the span
of all these differences. For \(j=0\) the count is at most one.
For \(j>0\) the intersection lattice in that span
contains \(j\) independent bounded vectors, so has bounded
covering radius there by rounding in their basis.
Packing its bounded Voronoi cells gives a count at most a
constant divided by the covolume in the span.
In dimensions one, two and three the covolume is bounded below
by \(\lambda_1(A),\lambda_1(A^*),1\) respectively.
Use (1) and sum (2) over unit intervals up through \(2h+O(1)\)
to prove (4). The shift \(y\) can depend on the vertex.

For the three-cubes application assume a critical compatible
row and no representation. Use \(\mathcal P=\{p:p\nmid3n\}\),
with \(P_p=J(U_p)\), and the power windows with
\(1<\alpha<5/4\) and a small fixed \(\delta>0\) as allowed there.
Set \(T=\log X\). At every covered modulus away from \(3n\)
we have \(\lambda_1(\Lambda(q))\gg T^{-4/3}\).
It follows from (1) and Minkowski that \(G(q)\le K=C_1\log T\)
with fixed \(C_1\) and large \(T\).
All the auxiliary bits together have log product
\(O(\exp(\sqrt K))=o(T)\). Thus for any base \(m\) supported in
\(\mathcal P\) inside the power window, with a fixed positive
fraction of its logarithmic width and extra-factor allowance
still available, the entire random cube is covered.
The base may also have any distribution on such moduli,
independent of the bits. By (1) and (2) both normalized lattices
are tight in these averages.

In particular we may include in the random base an independent
multiplicative Følner average over \(\mathcal P\), with total
logarithmic cost \(o(T)\), by choosing boxes of prime exponents
with lengths tending to infinity for every fixed prime, as slowly
as needed. The final random moduli then satisfy the hypothesis
of the [affine density theorem](Dec29FXAffineRigid.md).
Here \(\lambda(q)/q^{4/3}\) of that theorem is the first minimum
of \(\Lambda(q)^*\) in maximum norm. Hence its tightness away
from zero gives
\[
                M(q)/q^{4/3}\longrightarrow0
                              \quad\text{in probability}.           \tag{5}
\]
The same holds at any fixed multiplier of \(q\) supported in
\(\mathcal P\). For any fixed finite set of such multipliers,
the minimizing representatives at all of them and at \(q\)
therefore coincide with probability tending to one. Their
differences lie in the difference lattice at \(q\).

## Scope

This proof remains on paper, including its use of the earlier
power windows and entropy argument. Neither a critical row nor an
integer representation has been constructed by it.
