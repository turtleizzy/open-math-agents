# Transport through a plane of short normals

This is an elementary paper lemma for the general signed
three-cubes problem. The use of a grid is inspired by
[the earlier crossing arguments](Dec30HAGrid.md).
Here the two coordinates are exponents of the fixed primes 2 and 3.
The result separately handles the case where a local plane stops
changing its shape. No distribution or dynamical hypothesis is
needed for this lemma.

## Statement

Fix \(n\ne0\) and a row as in [Digits](Dec30SCritDigits.md).
Thus the triples are coherent under divisibility and satisfy
\(F(T(q))\equiv n\bmod q^2\), with \(F=\sum_i X_i^3\).
Let \(U_p\) denote their local limits. Write
\[
  r_p=\min_i\nu_p(U_{p,i}^2),\quad
  P_p=p^{-r_p} J(U_p),\qquad J(X)=(X_i^2)_i .
\]
These lines are primitive at every prime. Let \(L(q)\) be the
integer vectors on this line modulo every \(p^e\Vert q\),
with the scalar free at each prime. Use Euclidean lengths for
these vectors. Write \(\ell_1(q),\ell_2(q),\ell_3(q)\) for the
successive minima of \(L(q)\), and
\[
  \lambda(q)=q^{-2/3}\ell_1(q),\quad
  R(q)=\ell_1(q)M(q)/q^2,\quad
  \epsilon_n=(10^8|n|)^{-1}.
\]
Here \(M(q)=\|Z_q\|_\infty\) for any minimum representative
\(Z_q\equiv T(q)\bmod q\) with \(q^2\mid F(Z_q)-n\).
The representatives for all moduli can be fixed arbitrarily
among these minima.

**Transport lemma.** For all sufficiently large real \(Y\)
depending only on \(n\), suppose \(b\ge1\) and
\[
       \lambda(b)\le Y^{-10000},\qquad
       R(bm)\le\epsilon_n\quad(1\le m\le Y^{3000}).                \tag{1}
\]
There are a modulus \(q=bm\) with \(m\le Y^{2500}\) and a
shortest nonzero \(v\in L(q)\) such that \(a=v\cdot Z_q\)
satisfies
\[
                    a\equiv v\cdot Z_h\pmod h
                              \qquad(1\le h\le Y).                \tag{2}
\]
If \(\ell_2(b)/\ell_1(b)\ge Y^{10}\), one can use \(q=b\)
and any shortest \(v\) there.

## Basic comparisons

Write \(D=3|n|\). For \(q\mid u,w\) we have
\[
        q^2\mid D v\cdot(Z_u-Z_w)\qquad(v\in L(q)).                \tag{3}
\]
Indeed \(Z_u-Z_w=q V\) and \(q\mid3J(T(q))\cdot V\) by Taylor
expansion. Since \(r_p\le2\lfloor\nu_p(n)/3\rfloor\), the
multiple \(|n| v\) is on the original gradient line at \(q\).
This gives (3). For any \(q\) in the range of the second
condition of (1) and any vector \(v\),
\[
           |v\cdot Z_q|\le 2\epsilon_n q^2
                                     \frac{\|v\|}{\ell_1(q)}.     \tag{4}
\]
We also have \(mL(q)\subset L(qm)\subset L(q)\).
In particular the unnormalized successive minima do not decrease
and increase at most by a factor of \(m\).
The determinant of \(L(q)\) is \(q^2\) by primitivity and CRT.

## A single isolated direction

If \(q=bm\) with \(m\le Y^{2500}\) has
\(\ell_2(q)/\ell_1(q)\ge Y^{10}\), choose a shortest \(v\).
For every \(t\le Y^5\) the shortest direction at \(qt\) is
the same, and its shortest length is \(c_t\|v\|\) with
\(1\le c_t\mid t\), by the lattice inclusions. In particular
\(c_{2t}\ge c_t\) when \(2t\le Y^5\).
By (3) and (4),
\[
       (qt)^2\mid D c_t v\cdot(Z_{qt}-Z_{2qt}),\qquad
       |D c_t v\cdot(Z_{qt}-Z_{2qt})|
                                  \le10D\epsilon_n(qt)^2.
\]
Thus \(v\cdot Z_{qt}\) is unchanged upon doubling.

Take a power of two \(H\in[Y^3,2Y^3)\). For \(h\le Y\),
use doubling starting at both \(q\) and \(qh\), and then (3)
at \(qH\). We obtain
\[
         (qH)^2\mid D c_H v\cdot(Z_q-Z_{qh}).
\]
By (4) the absolute value is at most
\(2D\epsilon_n Hq^2(1+h^2)<(qH)^2\).
Consequently \(v\cdot Z_q=v\cdot Z_{qh}\), proving (2).

For the rest of the proof assume
\[
                \ell_2(bm)/\ell_1(bm)<Y^{10}
                                   \quad(m\le Y^{2500}).          \tag{5}
\]

## One plane and its local lengths

Take the rational plane \(A\) of the first two independent short
vectors at \(b\). Since \(\ell_1(b)\ell_2(b)\ell_3(b)\ge b^2\),
(1) and (5) imply
\(Y^{3000}\ell_2(b)<\ell_3(b)\). Hence at every \(bm\)
in (1) the first two minima are those of
\(L_A(bm)=L(bm)\cap A\). Use the Euclidean area determinant
on this plane. It satisfies
\[
       \tfrac12\ell_1(q)^2\le\det L_A(q)
                                     \le\ell_1(q)\ell_2(q).       \tag{6}
\]
For the lower bound take a reduced basis, obtained by completing
a shortest vector and subtracting a nearest multiple from its
partner. The partner's component along the first vector is at
most half the first length and its length is at least that of
the first vector. The upper bound uses any two independent
vectors realizing the minima.

Write \(N\) for a primitive integral normal to \(A\) and
\[
           c_p=\nu_p(N\cdot P_p)\ \in\mathbb N\cup\{\infty\}.
\]
For any rational line \(V\subset A\) with primitive integral
generator \(w\) put
\[
        d_p(V)=\min_{i,j}\nu_p(w_i P_{p,j}-w_jP_{p,i})\le c_p.
\]
Indeed matching \(w\) to the primitive \(P_p\) uses a unit
scalar modulo every attained positive power. At \(p^e\)
the local factor of the index of \(L_A(q)\) in the integral
plane is \(p^{2e-\min(e,c_p)}\). To see this, the integral
plane modulo \(p^e\) has \(p^{2e}\) elements and its intersection
with the line consists of the \(p^{\min(e,c_p)}\) multiples
of \(P_p\) killed by the normal pairing. Primitivity of \(N\)
identifies the integral plane modulo \(p^e\) with the kernel
of that pairing, by completing the normal to an integral
unimodular matrix. The local factor for the length
\(l_V(q)\) of a generator of \(V\cap L_A(q)\) is
\(p^{\max(0,e-d_p(V))}\) by the cross products.

In particular
\[
              H_V(q)=\log\det L_A(q)-2\log l_V(q)
\]
is a constant plus a sum over the prime exponents. At prime
\(p\), for \(e\le c_p\) the summand is
\[
              (e-2\max(0,e-d_p(V)))\log p.                        \tag{7}
\]
It increases and then decreases with slopes \(\log p,-\log p\),
with either portion possibly absent on a given interval.
For \(e\ge c_p\) with finite \(c_p\) the summand is constant.
Moreover for such \(e=\nu_p(q)\) there is the exact identity
\[
                            L_A(pq)=p L_A(q) .                    \tag{8}
\]
This follows from the index ratio \(p^2\) and the inclusion.
By (5) and (6), \(H_V(q)<10\log Y\) for every \(V\) throughout
(5), and \(H_V(q)\ge-\log2\) wherever \(V\) is shortest there.

## Crossing when the plane changes at 2

Put \(u=\log Y\), \(E=\lceil100u/\log2\rceil\),
\(J=\lceil1000u/\log3\rceil\). First assume
\[
                     c_2\ge\nu_2(b)+E+2u/\log2 .
\]
For each \(1\le h\le Y\) consider the rectangular grid
\[
          q_{i,j}=b h 2^i3^j,\qquad 0\le i\le E,\quad 0\le j\le J.
\]
All multipliers are \(\le6Y^{1101}<Y^{2500}\). Use horizontal
and vertical edges and the same diagonal in every unit square.
Call a site balanced if \(\ell_2/\ell_1\le100\).

For adjacent sites \(q,q'\), the ratios to \(q_0=\gcd(q,q')\)
are at most 6. If both are unbalanced, their shortest directions
coincide. Indeed a shortest vector at \(q\) multiplied by
\(q'/q_0\) belongs to \(L(q')\) and has length at most
\(36\ell_1(q')\). If both are balanced, the projections of
\(Z_q,Z_{q'}\) onto \(A\) coincide. To prove this take two
independent vectors \(v\in L_A(q)\) of lengths
\(\le100\ell_1(q)\) and use (3) at \(q_0\). By (4),
\[
 |D v\cdot(Z_q-Z_{q'})|
       \le 200 D\epsilon_n(q^2+6(q')^2)< q_0^2 .
\]
Thus both pairings vanish.

No unbalanced component can meet both sides \(i=0,E\).
Such a component would have one shortest direction \(V\).
For each fixed \(j\), \(H_V(q_{i,j})\) has the form (7) as
a function of \(i\), up to a constant. The maximizing index in
\([0,E]\) can be taken the same for every \(j\), by clipping
the top of (7) to this interval. One endpoint is distant by
at least \(E/2\) from this index. At an unbalanced site of the
component on that side, \(H_V\ge-\log2\). Moving along its row
to the maximizing index increases \(H_V\) by at least
\((E/2)\log2\), impossible by (5) and (6).

It follows that a balanced path joins the sides \(j=0,J\).
For completeness, surround the four sides by four new vertices
in cyclic order, coning each side to its new vertex and filling
the corner triangles. Color the left and right new vertices
unbalanced and the top and bottom ones balanced. In each triangle
with two colors join the midpoints of its two mixed edges.
The path starting at the outer top-left edge must end at another
outer mixed edge, since each interior midpoint has degree two.
Along it the vertices on each color side form a path in that
color, allowing repetitions. Its ending edge therefore gives
either the excluded left-right crossing or the stated
top-bottom one. Remove the outer vertices to obtain the
corresponding path in the original rectangle.

For each \(h\), choose one balanced path and denote its first
and last moduli by \(s_h,t_h\). The projection onto \(A\) is
constant along this path. Use \(q=s_1\) and choose a shortest
\(v\) there. At the common divisor \(b3^J\) of \(t_1,t_h\) we
have \(3^Jv\in L(b3^J)\). Substituting the equal projections
into (3) gives
\[
                    b^2 3^J\mid D v\cdot(Z_{s_1}-Z_{s_h}).
\]
The right side is \(O(D\epsilon_n b^2Y^{303})\) by (4),
since \(s_h\le 2bY^{101}\) and \(\|v\|\le2Y^{100}\ell_1(b)\).
It vanishes. As \(h\mid s_h\), this proves (2).

## A linear functional after the shape stops changing at 2

Suppose now \(c_2<\nu_2(b)+E+2u/\log2\).
Put \(b'=b2^{\lceil110u/\log2\rceil}\). For each integer
\(1\le t\le Y^6\) choose any shortest vector \(v_t\) at \(b't\)
and set \(a_t=v_t\cdot Z_{b't}\).
Write \(H\) for the smallest power of two at least \(Y^{1000}\).
By (8), at \(b't2^j\) for \(2^j\le H\) the vector \(2^jv_t\)
is still shortest. All multipliers from \(b\) are within (5).
By (3) and (4) in consecutive doublings as in the isolated case,
\[
                         a_t=v_t\cdot Z_{b'tH}.                   \tag{9}
\]

There is a single rational linear functional \(\psi\) on \(A\)
with \(\psi(v_t)=a_t\) for all these \(t\).
First consider any integral relation \(\sum_i c_i v_{t_i}=0\)
with at most three terms and \(|c_i|\le2Y^{12}\). At \(b'H\)
the vectors \(Hv_{t_i}\) all belong to the lattice. Use (3)
with the common reference \(Z_{b'H}\) and (9), then take the
linear combination and cancel \(H\). This gives
\[
                        (b')^2 H\mid D\sum_i c_i a_{t_i}.
\]
By (4) the right side has absolute value
\(\le12D\epsilon_n (b')^2 Y^{24}\), hence vanishes.
These relations suffice. If the vectors span a line, each
is an integral multiple of the shortest \(v_1\) in \(L_A(b')\),
with multiplier of size at most \(Y^6\). Otherwise take two
independent ones and express the relation to any third using
the signed two-dimensional minors in a basis of \(L_A(b')\).
The minors are bounded by \(2Y^{12}\) via (6), because
\(\|v_t\|\le t\ell_1(b')\). This proves the assertion even
when no balanced site exists.

## Recovering all small residues

For each prime \(p\le Y\), choose the smallest power \(B\) of
\(p\) with \(B\ge Y^3\), so \(B\le Y^4\). Set \(q=b'B\).
If all the chosen \(v_{Bh}\), \(1\le h\le Y\), are parallel
to \(v_B\), they are nonzero multiples of \(v_B\).
Linearity gives \(v_B\cdot Z_{qh}=a_B\) for every such \(h\).
This proves (2) with this \(q\).

Otherwise, for this prime choose \(h\le Y\) such that \(v_B\)
and \(v_{Bh}\) are independent. In \(L_A(q)\) their span over
the integers has index \(m\le2h\), by (6) and
\(\|v_{Bh}\|\le h\ell_1(q)\).
Since \(Bv_1\in L_A(q)\) there are integers \(x,y\) with
\[
               m B v_1=x v_B+y v_{Bh},\qquad
               m B a_1=x a_B+y a_{Bh}.
\]
The second identity uses \(\psi\). Apply (3) at \(q\) to get
\[
           q^2\mid DmB(v_1\cdot Z_q-a_1),\qquad
            B\mid Dm(v_1\cdot Z_q-a_1).
\]
The remaining power \(B/\gcd(B,Dm)\) is at least
\(Y^2/(2D)>Y\). Therefore \(a_1\equiv v_1\cdot Z_{p^j}\bmod p^j\)
for all \(p^j\le Y\), by compatibility.

If the parallel case never applied, this holds at every such
prime. CRT and compatibility yield (2) with \(q=b'\) and \(v_1\).
All reference moduli used are among those in the conclusion.
This proves the transport lemma.
