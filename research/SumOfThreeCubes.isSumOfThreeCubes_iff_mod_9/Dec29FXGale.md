# Six quadratic directions at all moduli

For \(F(U)=\sum U_i^3\), write \(J(U)=(U_i^2)_i\). Fix any nonzero
integer \(n\not\equiv4,5\bmod9\). Use maximum norms. Given local
solutions \(U_p\in\mathbb Z_p^3\), write \(U=(U_p)_p\) and define
\[
       M(q)=\min\{|T|:T\in\mathbb Z^3,\quad
                     T\equiv U\bmod q,\quad F(T)\equiv n\bmod q^2\}.
\]
A minimizer exists, by first taking a representative modulo \(q^2\).
The minimizing family is compatible at all moduli.

**Result.** At every such level one can choose \(U\) with **no rational
local limit at any prime**, even projectively in the gradients, and
\[
                \max_{X\le q<2X} M(q)\asymp_n X^{19/12}
                   \qquad (X\ \text{sufficiently large}).                 \tag{1}
\]
In fact there are three fixed quadratic points of the affine surface,
each with its conjugate. At every prime at least one of these six
points is in \(\mathbb Z_p^3\). Any choice among the available points
satisfies the upper bound. Independent uniform choices satisfy the
lower bound almost surely. All the implicit constants in (1) can be
fixed before these choices.

There is a further estimate for the number of large values. Put
\[
           N(X,c)=\#\{q:X\le q<2X,\quad M(q)\ge c q^{19/12}\}.
\]
Every choice satisfies \(N(X,c)\ll_{n,c}X^{1/4}\) for \(c>0\).
Almost surely, for some \(c>0\) depending on the choices and some fixed
\(C>0\),
\[
          N(X,c)\gg_{n,c} X^{1/4}(\log X)^{-C}
                             \quad\text{for arbitrarily large }X .       \tag{2}
\]
One may decrease \(c\) to absorb any additional dependence of the
constant on the choices.

The exponent in (1) is between the [typical exponent \(5/3\) for
the full local law](Dec29FXAllMetric.md) and the [upper bound with
a rational center](Dec29Seven.md). The latter can be attained up to
\(q^\epsilon\) with nonrational limits at [half the primes by
density](Dec29FXMoving.md). The result here leaves open the minimum
possible exponent when no local limit is rational. It does not give
an integral point.

## Six local options

Use the fields
\[
       K_1=\mathbb Q(\sqrt{13}),\qquad K_2=\mathbb Q(\sqrt{17}),\qquad
       K_3=\mathbb Q(\sqrt{221}).
\]
Each prime splits in at least one field, by multiplying square classes
at odd unramified primes. At 2 use \(17\equiv1\bmod8\), at 13 use
\(17\equiv4\bmod13\), and at 17 use \(13\equiv8^2\bmod17\).
We will choose the triples \(U_i\) as three conjugate pairs, numbered
\(i=1,\ldots,6\), so that at each split prime **one of the two
embeddings in that pair is integral**. We also require that the six
columns \(P_i=J(U_i)\) be in general position, meaning no three
projectively collinear and no conic through all six.

First let \(n\) be a noncube. Use a binary cubic pencil
\((X_1,X_2,X_3,D)\) from the [uniform center construction](UniformAllTargets.lean)
and [local center criterion](UniformLocalCenterCriterion.lean),
with the [pencil conditions](UniformPrimeProgressions.lean) and the
[checked base condition](UniformFirstBaseFree.lean), as in
[the node construction](Dec29FXMoving.md#choosing-a-node). Its integral
forms satisfy
\[
  \sum X_j^3=nD^3,\qquad (D(1,0),D(0,1))=1,
           \qquad D\text{ irreducible over }\mathbb Q,
\]
and some \(X_j\) is not proportional to \(D\). For the last point,
the pencil has a fixed bound on common divisors of the denominator
and one numerator at primitive arguments. Proportionality would give
an integral multiple, by the coprime endpoint coefficients, contradicting
that bound as the denominator grows. No prime-values result is required.

The projective map \([X_1:X_2:X_3]\) has no base point, since such
a point would be a root of \(D\), forcing \(D\) to divide all three
numerators. Its image is not a line. Indeed, in that case write the
three forms as \(A,B,aA+bB\), after permutation, with \(A,B\)
independent and \(a,b\) rational. For the binary cubic
\(f(u,v)=u^3+v^3+(au+bv)^3\), three distinct linear factors over
the algebraic closure would give three pairwise coprime cubics in
the span of \(A,B\) whose product is a multiple of \(D^3\).
They must be cubes of distinct linear forms up to scalars, impossible
by linear independence. With exactly two factors they are rational,
and both evaluations must be proportional to \(D\), also impossible.
With a triple factor, comparison of coefficients gives \(ab=0\),
and \(f=u^3\) or \(v^3\), forcing \(n\) to be a cube. A constant
projective map is already excluded by absence of base points.

The image is therefore an irreducible plane cubic over the algebraic
closure, by the degree of the pullback of a line. No quadratic relation
can hold on \([X_1^2:X_2^2:X_3^2]\). Such a relation would give an
even quartic divisible by the cubic defining the image. The cubic
would then be invariant up to scalar under each independent change
of sign, since there is room for only one cubic factor. Its monomials
would have equal parities in each coordinate, giving a nonconstant
common factor since its degree is odd. This contradicts irreducibility.
For \(n=m^3\), instead use the integral family
\[
                 m(9t^4,\ 3t-9t^4,\ 1-9t^3)
\]
at denominator one. Its six pairwise products of squared coordinates,
including squares, have distinct orders \(16,10,8,4,2,0\) at zero,
so again no conic contains the projected gradients.

Here is the integral specialization for a pair with field
\(\mathbb Q(\sqrt d)\) in the noncube case. Set \(b=D(1,0)\ne0\)
and use
\[
                     (s,t)=(b,x+y\sqrt d),\qquad x,y\in\mathbb Z .
\]
For all but finitely many \(y\), the polynomials
\(D(b,T+y\sqrt d),D(b,T-y\sqrt d)\) have nonzero resultant, since
a common root requires a fixed difference of two roots of \(D(b,T)\).
Use such \(y\) divisible by \(6b\). At \(p\mid b\) take \(x\equiv1\)
and at \(p\mid6,\ p\nmid b\) take \(x\equiv0\bmod p\). Both
denominators are then units at split primes in this list. At each
other split prime dividing the norm of the resultant prescribe \(x\)
so one denominator is a unit. This is possible because the translated
polynomial is nonzero modulo \(p\) by \(D(b,0)=b^4\), and has degree
at most three. At the remaining split primes the resultant itself
precludes simultaneous vanishing. By CRT there are infinitely many
\(x\), omitting actual zeros of the denominators. Thus the admissible
pairs \((x,y)\) are Zariski dense. The same density is immediate for
the polynomial family at cube levels.

The conjugate arguments \(x+y\sqrt d,x-y\sqrt d\) are obtained by an
invertible linear change over the algebraic closure. Consequently all
six arguments can meet any nonempty Zariski open condition. General
position is such a condition. Successively choose distinct points on
the squared image avoiding the lines determined by previous pairs,
and at the last step also the conic through the first five. Those five
impose independent conditions on conics, by using products of two lines
through the other four. We may also avoid all zero coordinates.
In particular, each \(P_i\) differs projectively from its conjugate,
so at every available embedding its projective direction is irrational.

## Quadrics and a pair of quintic maps

Let \(K\) be the compositum of the three fields. View \(P\) as a
\(3\times6\) matrix of columns \(P_i\). There is a unique expansion
over \(K\)
\[
                    X X^{\mathsf t}=\sum_i Q_i(X)P_iP_i^{\mathsf t}.
                                                                         \tag{3}
\]
Indeed the six symmetric matrices form a basis by the conic condition.
The quadrics \(Q_i\) are permuted like the columns by Galois, and
\(Q_i(P_j)=\delta_{ij}\). Each is absolutely irreducible, since
two lines cannot contain five of the columns. Distinct quadrics have
exactly the four common columns as their projective intersection.
For a direct proof, in (3) at most four terms are then nonzero. With
\(k\le3\) terms the matrix on the right has rank \(k\). With four
terms it has rank at least \(3+3-4=2\). Thus exactly one term is
nonzero. The same arguments work in all sufficiently large residual
characteristics. In particular
\[
                \mathcal Q(X)=\prod_i Q_i(X)
\]
is rational, of degree twelve, and has no nonzero rational zero.
A zero at a rational point would also be a zero of the conjugate
quadric, hence an irrational projective column.

Take a matrix \(R\) of size \(3\times6\) whose rows form a basis of
the kernel of \(P\), with columns permuted in the same way as those
of \(P\). Such a basis exists by taking conjugate pairs of entries
in the three quadratic fields. These tuples form a six-dimensional
rational space spanning \(K^6\) over \(K\), and \(P\) maps them
onto \(\mathbb Q^3\) by the rank after scalar extension.
The columns \(R_i\) are the Gale transform. They are again in general
position. Any three give a nonsingular minor, since a vector of
\(\ker P\) supported on the complementary three columns must vanish.
For any six columns with this property a dependence of their
symmetric squares must have all six coefficients nonzero by products
of lines. A dependence \(R\,\operatorname{diag}(c)R^{\mathsf t}=0\)
would then give
\[
 P=A R\,\operatorname{diag}(c),\qquad
      P\,\operatorname{diag}(1/c)P^{\mathsf t}=0
\]
with \(A\) invertible, a contradiction. Define \(H_i(Y)\) for the
\(R_i\) as in (3).

There are integral homogeneous quintic maps \(\Phi,\Psi\) and nonzero
rational constants \(a,b'\) such that
\[
 \begin{split}
 H_i(\Phi(X))&=a\prod_{j\ne i} Q_j(X),\\
 Q_i(\Psi(Y))&=b'\prod_{j\ne i} H_j(Y).                                \tag{4}
 \end{split}
\]
To see this, take an indeterminate vector \(X\), write \(D_Q\) for
the diagonal matrix of \(Q_i(X)\), and observe that
\(R D_Q^{-1} R^{\mathsf t}\) has rank one. Indeed the kernel of
\(P D_Q P^{\mathsf t}\) is carried isomorphically to that of
\(R D_Q^{-1}R^{\mathsf t}\) by
\(D_Q P^{\mathsf t}u=R^{\mathsf t}v\), with the inverse obtained by
rearranging the same equation. Now
\[
         \mathcal Q(X) R D_Q^{-1}R^{\mathsf t}
             = \sum_i\left(\prod_{j\ne i}Q_j(X)\right)R_i R_i^{\mathsf t}
\]
is a rational symmetric polynomial matrix of degree ten with relatively
prime entries, since the six products have no common factor and the
symmetric squares are a basis. A rank-one polynomial matrix of this
kind equals a nonzero rational constant times \(\Phi\Phi^{\mathsf t}\).
Divide a nonzero column by its polynomial gcd. All columns are
polynomial multiples of the resulting primitive vector by unique
factorization. Symmetry forces the tuple of multipliers to be a
polynomial multiple of the same vector, and the gcd condition forces
this last polynomial to be constant. This also gives homogeneity of
degree five, and we can clear constant denominators. Comparing in the
basis \(R_iR_i^{\mathsf t}\) gives the first identity. Exchanging \(P,R\)
proves the second. Applying (4) twice shows that projectively these
maps are inverse wherever all the initial quadrics are nonzero,
by (3). In particular they are dominant.

## Two height estimates

For each \(q\) let \(\Lambda(q)\) consist of the integral vectors
\(v\) lying modulo every \(p^e\Vert q\) on the line of the chosen
column \(P_i\), using a primitive local generator. These generators
agree with \(J(U_p)\) up to a unit outside finitely many primes.
The minimum \(\rho(q)\) of the nonzero vectors satisfies
\[
         M(q)\ll q^2/\rho(q),\qquad
                          \rho(q)\gg q^{5/12}.                          \tag{5}
\]
The first bound follows from [lattice transference](Dec29Seven.md#three-lattice-bounds).
The integral lattice perpendicular to the chosen primitive directions
modulo \(q\) has three independent vectors of size \(O(q/\rho(q))\).
Reduce an initial representative of \(U\bmod q^2\) by \(q\) times
these vectors. The cubic congruence is preserved by Taylor expansion
because \(J(U_p)\) is an integral multiple of the primitive direction.

For the second bound, and for counting, we have a fixed nonzero
integer \(B\) such that for \(v\in\Lambda(q)\)
\[
            q^5\mid B\,\mathcal Q(v),\qquad q^2\mid B\,\Phi(v).         \tag{6}
\]
At a prime \(p^e\Vert q\) choosing column \(i\), the five quadrics
\(Q_j(v)\), \(j\ne i\), have valuation at least \(e-O_p(1)\),
in the splitting field with \(v_p(p)=1\), by reduction on that
line. All six have valuation at least \(-O_p(1)\). The losses vanish
outside a fixed finite set, by integrality of the coefficients and
of primitive representatives there. This proves the first divisibility.
Every entry of \(\Phi(v)\Phi(v)^{\mathsf t}\) has valuation at least
\(4e-O_p(1)\) by (4) and the expansion using the \(R_i\). The diagonal
entries give the second divisibility. For \(v\ne0\) we get
\(q^5\ll |v|^{12}\) since \(\mathcal Q(v)\ne0\). This proves (5)
and the upper bound of (1).

If \(M(q)\ge c q^{19/12}\) and \(X\le q<2X\), choose a shortest
\(v\ne0\) in \(\Lambda(q)\). Then \(|v|\ll_c X^{5/12}\), giving a
nonzero integral vector
\[
                       W=B\Phi(v)/q^2,\qquad |W|\ll_c X^{1/12}.
\]
There are \(O_c(X^{1/4})\) possibilities. Each determines \([v]\)
by (4). The content \(d\) of \(v\) is bounded in terms of \(c\),
since \(v/d\in\Lambda(q/(q,d))\) and (5) gives
\[
           |v|\gg d(q/d)^{5/12}.
\]
For each resulting \(v\) the nonzero integer \(B\mathcal Q(v)/q^5\)
is bounded in terms of \(c\) as well. This proves the claimed
upper bound on \(N(X,c)\).

## A short elementary sieve

Here and below a box is a product of bounded open intervals of positive
length. We record the sieve argument to specify fully the input for
sharpness. Let \(g\) be a nonzero integral polynomial of degree
\(r\ge1\) in \(d\) variables. Include all primes \(p\le2r\) and
all primes dividing its content in a fixed finite set \(S\).
Prescribe a residue class modulo a fixed integer supported on \(S\).
In a dilated box \(T I\) there are
\[
                   \gg T^d/(\log T)^{C}                                 \tag{7}
\]
points in this class with no prime outside \(S\) up to \(T^\epsilon\)
dividing \(g\), for some \(\epsilon>0\) and \(C>0\) depending only
on \(r\). We use boxes on which \(|g|\asymp T^r\), so the remaining
prime factors number \(O_r(1)\).

For \(p\notin S\) the density \(\omega(p)\) of roots modulo \(p\)
is at most \(r/p\) by induction on the variables. Extend it
multiplicatively to squarefree integers outside \(S\).
For \(k\le T^{1/2}\) in this set the count with \(k\mid g\)
equals
\[
          V T^d\omega(k)+O(T^{d-1}k)
\]
by counting each residue class in the box, with \(V>0\) fixed.
For \(z=T^\epsilon\) use disjoint bands
\(z^{2^{-j-1}}<p\le z^{2^{-j}}\) for \(j\ge0\), omitting \(S\).
There are \(O(\log\log T)\) nonempty bands, and each has
\(\sum_p\omega(p)\le C_r\) uniformly. Indeed
\(\#\{m<p\le2m\}\le m\log4/\log m\) for integers \(m\ge2\) by the
central binomial coefficient. Summing the resulting reciprocal bounds
over dyadic intervals between \(x\) and \(x^2\) gives a bounded sum.

In band \(j\) let \(E_{j,h}\) be the sum over \(h\)-element subsets
of the product of their divisibility indicators. For a sufficiently
large fixed \(m\), set \(r_j=2(m+j)\),
\[
 U_j=\sum_{h=0}^{r_j}(-1)^h E_{j,h},\qquad L_j=E_{j,r_j+1}.
\]
By the alternating binomial identity \(U_j\) is nonnegative and
bounds the sifted indicator from above, while \(U_j-L_j\) bounds
it below. A lower bound for the full sifted indicator is thus
\[
              \prod_j U_j-\sum_j L_j\prod_{i\ne j} U_i ,
\]
by telescoping. With independent divisibility indicators of probabilities
\(\omega(p)\), one has
\(\mathbb E U_j\ge\prod_{p\text{ in band}}(1-\omega(p))\ge e^{-2C_r}\)
and \(\mathbb E L_j\le C_r^{r_j+1}/(r_j+1)!\).
Choose \(m\) large enough that
\(\sum_j\mathbb E L_j/\mathbb E U_j\le1/2\). The independent
expectation of the lower bound is then \(\gg(\log T)^{-C}\).
In the expanded expression every squarefree product occurs at most
once and is at most
\(z^{\sum_j(r_j+1)2^{-j}}\le T^{1/4}\) for \(\epsilon\) small enough.
The total counting error is \(O(T^{d-1/2})\). This proves (7).

## Forcing large values with a single parameter

Clear constant denominators in the product of inverse quadrics, writing
\[
           g(Y)=B'\prod_i H_i(Y)\in\mathbb Z[Y_1,Y_2,Y_3],
                  \qquad v(Y)=\Psi(Y)
\]
with \(B'\ne0\). Enlarge a finite set \(S\) of bad primes to include
2 and 3, primes at denominators or vanishing constants in the preceding
identities, ramified primes, and primes at coordinate contents of
any columns or triples. We can also assume all local embeddings of
the triples are integral at the remaining primes and all the stated
general position and rank properties hold there.

Suppose \(p\notin S\) divides \(g(Y)\) and only one \(H_i(Y)\) vanishes
in the residue field over \(p\). Then \(p\) splits in the quadratic
field of \(U_i\), for the Frobenius permutation must fix \(i\). This
can be read directly by reducing the square roots in the three fields.
The corresponding embedding gives
\[
    v(Y)\equiv k P_i\bmod p^e,\qquad p\nmid k,\qquad e=v_p(g(Y)).       \tag{8}
\]
Indeed in (4) every \(Q_j(v(Y))\) with \(j\ne i\) vanishes modulo
\(p^e\), and \(Q_i(v(Y))\) is a unit. Apply (3) and divide one column
of the outer product by a unit coordinate. We call this the required
choice at \(p\). For a modulus divisible by \(p^e\), if this choice
is made then any representative \(T\) satisfies
\[
                      v(Y)\cdot T\equiv v(Y)\cdot U_i\bmod p^{2e}.     \tag{9}
\]
In fact \(T-U_i\equiv0\bmod p^e\) and the level congruence gives
\(3J(U_i)\cdot(T-U_i)\equiv0\bmod p^{2e}\).

Restrict to an integral affine line \(Y=A+tD\) such that all six
quadrics \(H_i(t)\) have degree two and are pairwise coprime in
\(K[t]\). Also require \(\Psi(D)\cdot(U_i-\bar U_i)\ne0\) for
all pairs. Such a line exists by dominance of \(\Psi\) and by choosing
its projective span to avoid the finite set of pairwise intersections
of the conics. Use the same letters \(v,g\) for the polynomials
restricted to this line. By polynomial CRT there is a unique polynomial
\(W(t)\) over \(K\) of degree less than 24 with
\[
                  W(t)\equiv v(t)\cdot U_i\bmod H_i(t)^2
                                               \quad\text{for all } i .
\]
It is rational by uniqueness and Galois symmetry. All six differences
are nonzero polynomials since the leading coefficient of
\(v(t)\cdot U_i\) differs from its conjugate. Enlarge \(S\) to include
the primes at the relevant denominators, resultants and polynomial
contents so that the unique-factor property for (8) holds at every
prime outside \(S\), the CRT identities can be reduced there, and
the sieve can be used. Choose a fixed sufficiently large prime
\(\ell\notin S\), and prescribe \(t\bmod\ell\) with
\[
         g(t)\not\equiv0,\qquad
         W(t)\not\equiv v(t)\cdot U_i\bmod\ell
                         \quad\text{for every available choice at }\ell.
                                                                         \tag{10}
\]
There are at most \(12+6\cdot23\) excluded residues by the degree
bounds, enlarging \(S\) to preserve nonvanishing if necessary.

Fix residue classes at \(S\) to keep the \(S\)-part \(b_0\) of
\(g(t)\) constant, by taking a sufficiently small neighborhood of
any fixed integer with nonzero value. Put
\[
                     q_0=|g(t)|/b_0,\qquad q=\ell q_0.
\]
If the required choices hold at all primes of \(q_0\), (9) gives
\[
                D_0 v(t)\cdot T\equiv D_0 W(t)\bmod q_0^2
\]
for a fixed integer \(D_0\ne0\) clearing the rational denominators,
with \(\ell\nmid D_0\). These two integers cannot be equal by (10)
and \(T\equiv U_\ell\bmod\ell\). Since \(|v(t)|\ll t^5\),
\(W(t)=O(t^{23})\), and \(q_0\asymp t^{12}\), this forces
\[
                        M(q)\gg q^{19/12}                              \tag{11}
\]
for large positive \(t\), independently of all choices at \(\ell\).

To see this at all large scales take \(X_j=(6/5)^j\).
For \(T_j=X_j^{1/12}\) there is a fixed positive interval \(I\)
such that \(t\in T_j I\) gives
\(X_j\le q<(6/5)X_j\) for large \(j\), by the leading term.
Use (7) with \(S\cup\{\ell\}\) and the stipulated residue classes.
There are \(\gg T_j/(\log T_j)^C\) samples. The events of satisfying
the required choices at \(q_0\) each have probability bounded below
by a positive constant, since at most a bounded number of primes
occur. They are independent for coprime \(q_0\)'s. Each sample shares
a prime with \(O(T_j^{1-\epsilon})\) others, since each such prime
exceeds \(T_j^\epsilon\) and the polynomial has boundedly many roots
modulo it. Hence the variance of the number of successes is
\(O(N_j T_j^{1-\epsilon})\), where \(N_j\) is the number of samples.
Chebyshev's inequality bounds the probability of no success by
\(O(T_j^{-\epsilon}(\log T_j)^C)\), a summable series. Almost surely
(11) therefore holds somewhere in each interval for all large \(j\).
Every sufficiently large \([X,2X)\) contains one such interval,
proving (1).

## Counting large values by three parameters

Return to the homogeneous \(g(Y),v(Y)\). Make a fixed rational change
of coordinates, clearing denominators, so that every \(R_{i,1}\) is
nonzero and every ratio \(R_{i,2}/R_{i,1}\) irrational. This is
possible by avoiding finitely many determinant equations, since
each \(R_i\) is distinct projectively from its conjugate. Here the
\(R_i\) are expressed in the new coordinates. Again allow enlarging
the fixed bad set \(S\). Take a bounded box \(I\) with first coordinate
positive and
\[
                          0<a<|g(Y)|<2a\quad(Y\in I)
\]
for some fixed \(a>0\). Prescribe a fixed progression at \(S\)
giving constant \(S\)-part \(b_0\). For each sufficiently large
prime \(\ell\notin S\) prescribe a residue class of \(Y\bmod\ell\)
avoiding \(g(Y)=0\) and with
\[
                     v(Y)\cdot(U_i-\bar U_i)\not\equiv0\bmod\ell
\]
for a pair split at \(\ell\). Such a class exists by dominance
and the root bound for nonzero polynomials over a finite field.

With \(\ell\) fixed let \(T=2^j\) and use the samples of (7)
in \(T I\) with the prescribed residues at \(S\cup\{\ell\}\).
Discard those where some prime \(p\notin S\) divides \(g(Y)\)
with more than one \(H_i(Y)\) vanishing above \(p\). The point
modulo \(p\) must then be zero or on one of the six lines of the
columns \(R_i\), by the intersection argument after (3) for the
Gale columns. For \(T^\epsilon<p\le T\) this costs
\(O(T^3\sum_{p>T^\epsilon}p^{-2})\) points. For \(p>T\), fix
\(Y_1,Y_2\). Up to clearing fixed denominators, \(p\) divides the
nonzero integer norm of \(Y_1R_{i,2}-Y_2R_{i,1}\) in a quadratic
field, of size \(O(T^2)\). Thus there are only \(O(1)\) such primes
for each pair, each allowing \(O(1)\) possibilities for \(Y_3\)
since \(R_{i,1}\) is a unit. The total loss is
\(O(T^{3-\epsilon}+T^2)\) after decreasing \(\epsilon\) if necessary.
We retain \(\gg_\ell T^3/(\log T)^C\) samples.

For each sample set \(q_0=|g(Y)|/b_0,\ q=\ell q_0\).
Determine the unique integer \(b(Y)\) in
\((-q_0^2/2,q_0^2/2]\) with the residues \(v(Y)\cdot U_i\) at
the prime powers in (9), using the required choices. This is
deterministic before sampling the local orientations. At least one
of the two specified options at \(\ell\) differs from \(b(Y)\) after
pairing with \(v(Y)\) and reducing modulo \(\ell\). Fix an option
working for at least half the samples at this scale. If that option
is taken and the required choices hold at the primes of \(q_0\), then
\(v(Y)\cdot T'\ne b(Y)\) for any representative \(T'\) at \(q\),
whereas (9) gives congruence modulo \(q_0^2\). Thus
\[
                 M(q)\gg_\ell q^{19/12},\qquad
                 X\le q<2X,\qquad X=\ell aT^{12}/b_0 .
\]

The required choices at \(q_0\) have probability uniformly bounded
below on these samples. Each sample shares a prime of \(q_0\) with
\(O(T^{3-\epsilon})\) others. Indeed up to \(T\) use the bound
\(O(T^3/p)\) on the number of points reducing into a degree-twelve
hypersurface. Above \(T\) use \(O(T^2)\) by the polynomial root
bound on a grid of side \(O(T)\) with distinct residues in each
coordinate, partitioning into \(O(1)\) such grids if necessary.
The variance argument for (11) shows that almost surely at every
sufficiently large scale a positive fraction of the selected samples
satisfy their requirements at \(q_0\). This assertion holds
simultaneously for every fixed auxiliary prime in the countable list.
For each \(\ell\) at least one of its two options is selected at
infinitely many scales, as determined before randomization. The
independent choices at the auxiliary primes almost surely realize
such an option for at least one \(\ell\), since each probability
is at least \(1/6\).

Finally, for fixed \(q\) the vectors \(v(Y)\) from successes are
in the same \(\Lambda(q_0)\) and have size \(O(q_0^{5/12})\).
By the spacing in (5) only boundedly many can occur. Each vector
determines \([Y]\) by the inverse projective maps. On that line
the size of \(g(Y)\) fixes the scale up to sign. This proves (2).
## Lean coverage

* [GaleRank](Dec29FXGaleRank.lean) proves the rank identity for full
  Gale matrices and reciprocal diagonal entries. [GaleMap](Dec29FXGaleMap.lean)
  proves the corresponding rank identity after multiplication by the
  product of the entries, the iteration of the five-factor products
  and projective recovery assuming the two formulas in (4).
* [GaleFactor](Dec29FXGaleFactor.lean) proves the primitive symmetric
  factorization over a domain with normalized gcd. Its theorem
  `gale_factor` applies it given the primitive matrix over that
  domain and the two Gale matrices over an extension field.
  [GaleConic](Dec29FXGaleConic.lean) proves the intersection and
  nonvanishing arguments using separating linear forms for the columns,
  the expansion (3), and for nonvanishing the conjugate-zero and
  irrationality hypotheses.
* [GaleLocal](Dec29FXGaleLocal.lean) proves the two multiplicity
  calculations underlying (6) and the one-factor recovery in (8)
  over a commutative ring. [GaleScalar](Dec29FXGaleScalar.lean)
  combines a scalar congruence with the auxiliary-prime exclusion
  and gives the height inequality leading to (11).

The specializations and fields, polynomial construction of the
primitive matrices, integral normalization, passage through local
fields, lattice estimates, sieve, probability and counting are paper
arguments. These files do not formalize the asymptotic results.
