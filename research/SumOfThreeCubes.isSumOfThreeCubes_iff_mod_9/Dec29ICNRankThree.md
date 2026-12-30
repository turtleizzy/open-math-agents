# Simultaneous ranks three and two at a cube-free level of valuation one

Let \(n=3k>0\) be cube-free, with \(3\nmid k\). Put
\[
                      R=\operatorname{rad}(k),\qquad K=R^3/k .
\]
Both \(k\) and \(K\) are cube-free and prime to three.

**Theorem on paper.** There are infinitely many positive cube-free
integers \(t\) with \((t,3k)=1\) for which the following hold together.

* Every prime divisor of \(t\) admits a cube root of \(n\) in
  \(\mathbf Z_p^\times\).
* The smooth projective curve
  \[
                    K h^3+t b^3=3                                  \tag{1}
  \]
  has odd rational rank at least three. It has three collinear
  rational marks giving two independent classes on its Jacobian.
  It admits an integral point with \(b\) a unit at every prime.
* The companion
  \[
                    x^3+y^3=k t                                    \tag{2}
  \]
  has even rational rank at least two. Here the assertion concerns
  rational points. We do not assert integral local points for (2).

The cube classes of the \(t\)'s can be taken linearly independent
over \(\mathbf F_3\). Given any finite set of primes \(p\equiv2\bmod3\),
\(p>7,\ p\nmid k\), we may prescribe \(v_p(t)\) in \(\{0,1,2\}\)
at all of them. Negating an eventual triple handles the negative
of the level.

For any rational point \((u/q,v/q)\) of (2) in lowest terms,
\(q>0\), an integral point of (1) with \(q\mid b\) gives
\[
           (X,Y,Z)=(u b/q,\ v b/q,\ R h),\qquad F(X,Y,Z)=3k .
                                                                    \tag{3}
\]
Conversely an integral triple on the plane \(uY=vX\) gives such
a point of (1). We give the exact local obstruction to \(q\mid b\)
for the point of (2) built in this proof. The theorem does not remove
this restriction, nor does it give integral points of (1) in general.

Compared with [the three-mark construction](Dec29ICNLine.md), the
new freedom is to hold the third coordinate of the split surface
fixed while varying its other two entries on an elliptic curve.
A height estimate gives independence of the marks on this family,
and the variable part of a root number has controlled valuations
at **every** prime \(2\bmod3\). The local assertion here concerns
the cube-free coefficient \(t\). The earlier theorem gives actual
locally integral planes in the original three variables, with
rank at least two.

The parity input is external to Lean as in the
[integer-coordinate argument](Dec26IntegerCoordinateBSD.md).
We use the [rank theorem over the rationals](https://math.mit.edu/~drew/openai-bsd/)
and the functional equation. Equivalently one can use the
[three-isogeny parity theorem](https://arxiv.org/pdf/1207.0431#page=2)
and the external finiteness of the Tate–Shafarevich group. The root
number formula used below is the same as in
[the earlier diagonal calculation](Dec29ICNDiagonal.md).

## Choosing the fixed coordinate

For a positive cube-free integer \(m\), let \(\rho(m)\) count distinct
prime divisors congruent to two modulo three, and let \(\delta(m)\)
equal 1 for \(m\equiv\pm1\bmod9\) or \(3\parallel m\), and 0 otherwise.
Write \(E_j\) for the Fermat cubic \(x^3+y^3=j\). Its sign is
\[
                   (-1)^{\rho(m)-\delta(m)-1}
\]
where \(m\) represents the cube class of \(j\) by a positive
cube-free integer. A negative exponent causes no ambiguity.

Let \(\sigma\in\{1,-1\}\) represent \(k\bmod3\). We will take
a large positive integer \(c\), writing
\[
                    E=n+c^3,\qquad W=n-c^3 .
\]
We require all the following:
\[
 \begin{gathered}
     k\mid c,\qquad c\equiv-\sigma\bmod3,\\
     E,\ |W|\ \text{cube-free},\qquad
     \rho(E)\ \text{even},\quad \rho(|W|)\ \text{odd}.
 \end{gathered}                                                     \tag{4}
\]
At any \(p\mid k\), the valuations of \(E,W\) are then \(v_p(k)\).
At three, \(E\equiv2\sigma,\ W\equiv4\sigma\bmod9\).
If \(k\) is odd take \(c\equiv4-n\bmod8\), giving valuations
2 and 1 of \(E,W\) at two. At seven when \(7\nmid k\), write
\(n\equiv s j\bmod7\) with \(s=\pm1,\ j=1,2,3\). Take
\(c^3\equiv-s\bmod7\), and when \(j=1\) require \(7\parallel E\),
possible by simple lifting. At five outside \(k\) we can use
\(5\mid c\). At the additional prescribed primes, impose the
requested valuation on \(W\) by simple lifting or avoidance.
The cubing map is bijective there. For zero valuation one may
take \(c\equiv0\bmod p\), and at a positive valuation \(E\) is
automatically a unit.

Here are details of simultaneously making the choices (4).
Include at least one additional prime \(p_0>7\), \(p_0\equiv2\bmod3\)
outside \(k\) and the previously prescribed primes, with
\(p_0\parallel W\). Use two more such primes, one per cubic,
as independent switches. At either prime take \(c\equiv0\) modulo
that prime or require valuation exactly two on its assigned cubic,
imposing a class modulo the prime cubed. The other cubic is always
a unit. At all remaining primes require both polynomials square-free.
For fixed choices the congruence and square-free conditions give
positive lower density. For the finite sieve combine the classes
by CRT, and at any free prime \(p\) exclude at most six residue
classes modulo \(p^2\). The product of the remaining proportions
is positive. The large-prime tails have density tending to zero
by [Hooley's cubic square-free sieve](https://doi.org/10.1515/crll.1968.229.147)
applied separately to \(c^3\pm n\), as in
[the simultaneous cubic sieve](reciprocal_squarefree_twists.md).
Both cubics are irreducible since \(3\parallel n\).

After removing all fixed prime powers and the possible switch
squares, the positive remaining factors of \(E,|W|\) are square-free.
Their residues modulo three are fixed independently of the switches,
since \(E,|W|\) are units with fixed residues and the switch squares
are 1 modulo three. Thus the parity of their respective inert counts
is fixed. Each switch changes exactly one total parity. This gives
(4). In particular \(E_E\) has sign \(-1\) and positive rational
rank.

## The split elliptic curve and the three marks

Use rational points on
\[
                      A B(A+B)=E .
\]
With its three rational flexes at infinity, this curve is birational
to \(Y(Y+E)=X^3\) by
\(X=-AB,\ Y=-A^2 B\), with \(A=Y/X,\ B=-X^2/Y\).
It is isogenous to \(E_E\), also seen directly from the nonconstant
map with coordinates \((9E\pm\Delta)/(6Q)\), where
\[
    J_1=A,\quad J_2=B,\quad J_3=-A-B,\quad Q=A^2+AB+B^2,\quad
    \Delta=(A-B)(2A+B)(A+2B).
\]
We have infinitely many choices arbitrarily close to a fixed flex
at infinity at the following finite set of primes:
\[
   \{p:p\mid W,\ p\nmid n\}\ \cup\
   \{7:\ 7\nmid k,\ n\equiv\pm1\bmod7\}.                         \tag{5}
\]
Specifically, take that flex as origin and take nonzero multiples
of a point of infinite order in suitable open subgroups at the
finitely many primes. Such subgroups have finite index by compactness.
We require a pole of some \(J_i\) at all these primes.
Each prime in (5) already admits a unit cube root of \(n\).
We do not prescribe poles at other primes. The resulting points
could have further poles.

Write
\[
 \begin{aligned}
   Y_0&=Q^3-27 n c^3=(\Delta^2+27W^2)/4,\\
   U&=(-9W+\Delta)/2,\qquad V=(-9W-\Delta)/2,\\
   M&=U^3+V^3=-27W Y_0=m r^3 ,
 \end{aligned}                                                      \tag{6}
\]
where \(m\) is positive cube-free and \(r\in\mathbf Q^\times\).
Thus \((U/r,V/r)\) is a rational representation of \(m\).
Use the three marks on \(D_m:a^3+m b^3=n d^3\) given by
\[
   [a_i:b_i:d_i]=
       [-3 c (QJ_i-3n):r J_i:-3(QJ_i-3c^3)] .                        \tag{7}
\]
They lie on the same line
\(r(c n d-c^3 a)=-3cQW b\).
We discard finitely many input points to keep distinct \(J_i\)
and nonzero \(d_i\). The marks are distinct by the projection
formula of [the split line](Dec29ICNLine.md). Since
\(QJ_i=J_i^3+E\), we have
\[
                 \frac{a_i}{d_i}
             =c\,\frac{J_i^3+c^3-2n}{J_i^3+n-2c^3} .               \tag{8}
\]
The [Lean identities](Dec29ICNRankThree.lean) include the
normalized points, their projections and the isogeny formulas.

## Independence by heights

Keep \(n,c\) fixed. For logarithmic absolute heights write \(h_0\).
For any permutation \(i,j,l\) of \(1,2,3\),
\[
                h_0(J_j)+h_0(J_l)=2h_0(J_i)+O(1).
\]
Indeed these are the two roots of
\(J_i T^2+J_i^2 T-E\), of coefficient height
\(2h_0(J_i)+O(1)\) since \(E\ne0\).
The sum of the two root heights differs from the polynomial height
by \(O(1)\) by multiplicativity of primitive polynomials and the
elementary archimedean bounds comparing product and coefficient
norms in degree two. For the coefficient height itself, write
\(J_i=u/v\) reduced. The entries \(uv,u^2,-Ev^2\) have common
factor dividing \(|E|\). Consequently the three heights differ
by \(O(1)\) and tend to infinity outside finite sets of input points.
Equation (8), a fixed invertible linear fractional transformation
of a cube, gives \(h_0(a_i/d_i)=3h_0(J_i)+O(1)\).

Identify \(D_m\) over the algebraic closure with the **same**
Fermat elliptic curve \(x^3+y^3=z^3\) by
\([a:b:d]\mapsto[a:\sqrt[3]m b:\sqrt[3]n d]\), and use
the flex \([1:-1:0]\) as origin there. Denote the three resulting
points by \(P_i\). With \(z=1\), the projective height differs
from \(h_0(x)\) by \(O(1)\) uniformly, by the relation
\(y^3=1-x^3\) at every place. The standard comparison with the
Néron–Tate height on this fixed elliptic curve now gives
\[
                 3\widehat h(P_i)=3h_0(J_i)+O(1).
\]
Here the hyperplane class is three times the chosen origin. In
particular the bounded difference is independent of the variable
twist \(m\).

We have \(P_1+P_2+P_3=0\). Outside finitely many split points
all three canonical heights lie in \([H,5H/4]\) with \(H>0\).
Then \(P_1,P_2\) are independent. Indeed for the pair of heights
\(p,q\) and height \(s\) of their sum, the quadratic form
\(p x^2+(s-p-q)xy+q y^2\) is bounded below by
\(H(x^2+y^2)/4\). Apply the canonical height formula to each
integer combination. Hence on the rational Jacobian the two
classes \(\mathcal H-3[P_1]\) and \([P_2]-[P_1]\), with the
marks understood via the identification, are independent.
Here \(\mathcal H\) denotes the hyperplane class.
The [height inequalities in Lean](Dec29ICNRankThreeHeight.lean)
include the independence argument given the quadratic height formula.

The map with coordinates
\[
             X=n a d/b^2,\qquad Y=n a^3/b^3
\]
from \(D_m\) to \(Y(Y+nm)=X^3\) is nonconstant. It induces an
isogeny from its Jacobian, so the rank of \(D_m\) is the rank
of \(E_{nm}\).

## The cube-free coefficient

The following arithmetic facts hold for every split point selected
as above:
\[
 \begin{gathered}
      3\nmid m,\quad m\equiv\pm2,\pm4\bmod9,\\
      v_p(m)=v_p(W)\quad(p\mid k\text{ or }p\equiv2\bmod3),\\
      p\mid m,\quad p\nmid k
             \quad\Longrightarrow\quad n\in\mathbf Z_p^{\times3}.
 \end{gathered}                                                     \tag{9}
\]
Here the last notation means a cube of a unit.

If one \(J_i\) has a pole at \(p\), exactly two have the same
pole order \(e>0\), and the third has valuation \(v_p(E)+2e\).
This follows from their sum zero and product \(-E\).
As \(Q\) can be computed from any two of them, it has valuation
\(-2e\). Then \(Y_0/Q^3\) is a \(p\)-adic unit cube since it
is 1 modulo \(p\), and at three it is 1 modulo 9.
Consequently \(m/W\) is a local cube. Since \(m,|W|\) are both
cube-free it is a unit cube. In particular this applies to all
primes in (5). At \(p\mid k\) with integral \(J_i\), exactly one
is divisible by \(p\), since \(1\le v_p(E)\le2\). Thus \(Q\)
is a unit and again \(m/W\) is a unit cube since \(p\ne3\) and
\(p\mid nc\).

For any remaining odd inert prime \(p\equiv2\bmod3\), we have
integral \(J_i\) and \(p\nmid W\). By (6), \(Y_0\) is a unit,
since \(-3\) is nonsquare in \(\mathbf F_p\).
Two has already been covered as it always divides \(W\).
At any remaining prime \(p\ne3\) with integral \(J_i\) and
\(p\nmid nW\), a prime divisor of \(m\) must divide \(Y_0\).
If \(c\) is a unit, \(Q/(3c)\) is a cube root of \(n\) modulo \(p\)
and lifts. If \(p\mid c\), we have \(Q=0\bmod p\) and
\(QJ_i=J_i^3+E\) yields \(n\equiv-J_i^3\bmod p\).
The relevant field calculations are in
[the prime identities](Dec29ICNRankThreePrime.lean).

At three, poles give \(m\equiv\pm W\equiv\pm4\bmod9\).
With integral \(A,B\), both equal \(\sigma\bmod3\).
Thus \(Q=3q_0\), \(q_0\equiv1\bmod3\), and \(27\mid\Delta\).
Here and below divisibility of rationals locally is in \(\mathbf Z_p\).
We get
\[
      Y_0/27=q_0^3-nc^3\equiv4\bmod9,\qquad
      M/729=-W(q_0^3-nc^3)\equiv2\sigma\bmod9 .
\]
Thus \(m\) is a unit congruent to \(\pm2\bmod9\), proving (9).
[Lean residue checks](Dec29ICNRankThreeResidues.lean)

We can now put \(t=m/k\), a positive cube-free integer prime
to \(3k\). The valuations prescribed in the theorem follow
from (9). In particular \(v_{p_0}(t)=1\). Repeating with \(p_0\)
chosen outside the support of all earlier choices gives independence
of the cube classes, by taking the last new prime in any relation.

## The two ranks

We have \(\rho(m)=\rho(|W|)\) odd and \(\delta(m)=0\).
Passing to the cube-free representative of \(nm\) preserves
the inert prime set exactly. At a prime of \(k\), its two
equal valuations add to 2 or 4, so reduction modulo three retains
the prime. The valuation at three is one, hence \(\delta=1\)
for this new representative. Thus
\[
                        w(E_m)=+1,\qquad w(E_{nm})=-1.
\]
The second curve already has rank at least two, so has rank at
least three by parity. Substituting \(a=Rh\) in \(D_m\) gives
(1) with this same rank.

For \(E_m\), the finite rational point of (6) is nontorsion.
To see this, reduction at good primes \(p\equiv2\bmod3\) gives
order \(p+1\) for the finite-field group, by bijectivity of cubing.
By injectivity of reduction on prime-to-\(p\) torsion and Dirichlet's
theorem, the rational torsion order divides 6. Indeed for a prime
\(l>3\) choose such \(p\equiv1\bmod l\), and take \(p\equiv5\bmod12\)
or \(p\equiv2\bmod9\) to bound the parts at two and three.
Nonzero two-torsion would require \(x=y\), by the inverse map
swapping coordinates with origin \([1:-1:0]\).
Nonzero three-torsion requires a different rational flex, hence
a zero coordinate by the Hessian. The other two points at infinity
are nonrational. Finite points of these two types would require
\(m\) to be twice a cube or a cube, respectively, excluded by
\(p_0\parallel m\). The rank of (2) is therefore positive and even.

## Unit multipliers in (1)

First solve \(a^3+m b^3=n\) integrally at each \(p\) with \(b\)
a unit. At every prime at which \(m/W\) has been shown to be
a unit cube, take \(a=c\) and \(b^3=W/m\).
At three the remaining \(m\equiv\pm2\bmod9\) case is soluble
with \(b=\pm1\) chosen so \(m b^3\equiv2\sigma\bmod9\), since
then \(n-m b^3\equiv\sigma\bmod9\) is a unit cube.
At any other \(p\mid m\) outside \(k\) use (9) and lift the
cube root of \(n-m\) with \(b=1\).

It remains to handle \(p\nmid3nm\) with integral \(J_i\).
For inert primes \(p\ge5\) take a unit \(b\) making \(n-m b^3\)
a unit, hence a cube. For \(p\ge13\) the Hasse bound on the smooth
plane cubic gives more than six points. At most three are at infinity
and at most three have \(b=0\), so an allowed point lifts.

For the remaining possibility seven, the choice (5) already covers
\(j=1\). For \(j=2,3\), the pair \((sA,sB)\) reduces to a solution
of \(a b(a+b)=j-1\bmod7\). Substituting the seven residues gives
\[
        M\equiv\begin{cases}
             s & j=2,\\
            -2s & j=3 .
        \end{cases}\pmod7
\]
Indeed \(Q\) is unchanged by simultaneous sign reversal, and
\(M\equiv-27s(j+1)(Q^3+27j)\).
The [finite check](Dec29ICNRankThreeResidues.lean) also verifies
the solutions \((a,b)=(s,1)\) and \((s,-1)\) for the coefficient
\(M\), respectively. Since \(r\) is a unit here, rescale \(b\)
by \(r\) and lift for \(m\).

At \(p\mid k\) any such local solution has \(p\mid a\), from
\(p\mid n,m\). Thus \(h=a/R\) is locally integral everywhere
and (1) has the asserted local points.

## What remains for the three original integral coordinates

If \(u/q,v/q\) in (2) are in lowest common terms, then
\((u,v)=1\). A prime dividing both would be prime to \(q\)
and its cube would divide \(m\). Formula (3) follows by expansion.
Conversely, an integer triple on \(uY=vX\) has
\(X=u j,Y=v j\) with \(j\) integral. Since \(k\mid Z^3\), we have
\(R\mid Z\), and \(h=Z/R,\ b=q j\) work. See
[the exact return calculation](Dec29ICNRankThreeReturn.lean).

For the choice \((u/q,v/q)=(U/r,V/r)\), the plane \(uY=vX\)
has a local integral triple at \(p\) **if and only if**
either \(n\) is a cube in \(\mathbf Q_p\) or \(A,B\) are both
integral at \(p\). At a local cube simply put \(X=Y=0\).
At all remaining primes we claim
\[
      v_p(q)=
       \begin{cases}
          0 & A,B\in\mathbf Z_p,\\
          e+\mathbf1_{p=3} & \text{some }J_i\text{ has pole order }e>0 .
       \end{cases}                                                  \tag{10}
\]

In the integral case at three, \(U,V\) are divisible by 9 by the
calculation of \(\Delta\), and \(v_3(r)=2\).
At \(p\mid k\) we have \(v_p(M)=v_p(W)=v_p(m)\), since \(Q\)
is a unit. At any other prime where \(n\) is not a local cube,
both \(W,Y_0\) are units, by the cube-root arguments in the proof
of (9). Thus \(r\) is a unit in these latter cases, and \(U,V\)
are integral by their polynomial formulas in
[the original line](Dec29ICNLine.lean).

In the pole case, after permuting the indices take \(J_1,J_2\)
to have valuation \(-e\), and \(J_3\) to have valuation at least
\(2e\). Then \(v_p(J_1-J_2)=v_p(2)-e\), by writing the difference
as \(2J_1+J_3\). The other two differences have valuation \(-e\).
So \(v_p(\Delta)=v_p(2)-3e\), and (6) gives
\[
       v_p(U)=v_p(V)=-3e,\quad v_p(Y_0)=-6e,\quad
       v_p(r)=\mathbf1_{p=3}-2e
\]
since \(m/W\) is a unit cube. This proves (10).

If \(q\) is a unit the local solution with unit \(b\) already
gives a triple. Otherwise \(p\mid b\) is necessary by the local
version of the return calculation. For \(p\mid n\) this is
impossible, since \(v_p(n)\) is 1 or 2 and
\(v_p(m b^3)\ge3\). At \(p\nmid n\) it would make \(n\) a
cube modulo \(p\), hence a \(p\)-adic cube since \(p\ne3\).
This proves the criterion.

The criterion concerns a specific mark of the rank-two-or-higher
curve (2). The argument does not show the absence of poles at the
remaining primes, or supply an alternative rational point of (2)
avoiding them. Even if every local test on the plane passed, the
integral equation (1) with \(q\mid b\) would remain.

The five linked RankThree Lean modules check the displayed algebraic,
height, finite-field, residue and return calculations. The sieve,
height theory, rational ranks, local lifting and assembly of the
simultaneous theorem are on paper.
