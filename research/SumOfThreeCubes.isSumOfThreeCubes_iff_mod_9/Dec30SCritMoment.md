# A fifth moment criterion and every smaller exponent

Use \(F(Z)=\sum_i Z_i^3\), \(J(Z)=(Z_i^2)_i\).
For a compatible row of integer triples at level \(n\), write
\[
            W(q)=M(q)/q^{4/3},\qquad
            E_C(X)=\#\{q\le X:W(q)>C\}
\]
as in [the sparse criterion](Dec30SCritSparse.md).
Here \(M(q)\) is the least maximum norm of a representative with
the prescribed residue modulo \(q\) and
\(F(Z)\equiv n\bmod q^2\). One may take these minimizing
representatives as the row.

This is a paper result. The lower bound for arbitrary rows uses
[the endpoint characterization](Dec30SCritEndpoint.md), hence the
affine paper input there. The construction uses the
[one-prime jet argument](Dec30SCritJet.md), independently of that
dynamical input. The combined statements have no Lean verification.

**Upper bounds.** At every signed integer
\(n\not\equiv4,5\bmod9\), for every \(\epsilon>0\) there is
one row and a constant \(C_0\ge1\) such that uniformly in real
\(X\ge1,\ C\ge C_0\),
\[
                     E_C(X)\ll_\epsilon C^{-5+\epsilon}X^{1/3}.    \tag{1}
\]
The row can be required to have \(W(q)\ll1\) on all prime powers,
and can have the other mixed bounds of the jet construction.
In particular for **each fixed** \(0<r<5\), there is a row with
\[
               \sum_{q\le X}(W(q)-C_0)_+^r\ll_r X^{1/3}.           \tag{2}
\]
The row and constants are allowed to depend on \(r,n\), and
\(x_+=\max(x,0)\).

**Criterion.** Existence of a row and a fixed \(C_0\ge1\) satisfying
(2) at \(r=5\) is equivalent to representation by three signed
integer cubes. More quantitatively, suppose there is no
representation but the limsup of \(E_C(X)/X^{1/3}\) is finite at
some \(C\). Write \(P\) for the rational point of the endpoint
characterization and \(H\) for its projective height. Then
\[
     \liminf_{C\to\infty} C^5
         \limsup_{X\to\infty} E_C(X)/X^{1/3}\gg_n H^2.            \tag{3}
\]
For the constructed rows at a noncube we also have the sharper
upper bound
\[
                  \limsup_{X\to\infty} E_C(X)/X^{1/3}\ll C^{-5}
                              \qquad(C\ge C_0),                    \tag{4}
\]
where the constant can depend on the row. The order of limits
in (3) and (4) matters. We have no general construction of (2)
at five and no proof of representation at every admissible level.

## Counting the multipliers at one prime power

At a cube take a constant solution. Otherwise use the prime
denominator, chart and Cantor construction of
[SCritJet](Dec30SCritJet.md). Thus \(p\) is fixed, \(B\) runs
over its powers, \(G\) is prime to \(p\), \(q=BG\), and \(t\)
is in a residue ball over \(\mathbb Z_p\). In the coordinates
of a fixed integral matrix \(M\), the local gradient at the pole
is on the line \((1,t,g(t))\). Take \(0<\epsilon\le1/10\),
\(\xi=\epsilon/100\), and decrease the auxiliary exponent
\(\beta\) in the jet bounds to at most \(\xi/100\).
Keep the planar and spatial tests and, if desired, the existing
tests for any fixed finite list of multiplier families. Here \(R\)
is a sufficiently large fixed sixth power of a power of \(p\).

We add tests at \(B=R^s\). For dyadic integers \(U,D\ge1\)
let \(d\ge1\) be least such that \(UD^3\le V=R^d\).
Only take \(s\ge2d\). For each \(G\in[U,2U)\) prime to \(p\)
say there is a hit if there are integers \(m,j,k\) with
\[
 \begin{gathered}
   p\nmid m,\qquad j\equiv mt,\qquad k\equiv Gm g(t)\bmod B,\\
              \max(G|m|,G|j|,|k|)< (BG)^{2/3}/D .                  \tag{5}
 \end{gathered}
\]
On a good parent \(d\) generations up, use
[the count (12) of SCritJet](Dec30SCritJet.md#the-additional-tests-for-mixed-moduli)
with its relative radius \(1/D\) and \(\eta=R^{-\beta(d+1)}\).
That parent estimate only requires \(s\ge2d\) and its earlier
auxiliary test. The hit probability is
\[
 \ll V^{-1}+D^{-1}\eta^{-2}(G/V)^{2/3}
             +D^{-2}\eta^{-1}(G/V)^{1/3}+D^{-3}
 \ll \eta^{-2}D^{-3}.
\]
Charge to the parent the removal of children at distance \(d\)
where the number of hits exceeds \(R^{\xi d}UD^{-3}\).
By summing expectations and Markov's inequality the proportion
removed is \(O(R^{2\beta(d+1)-\xi d})\). At given \(d\) there are
\(O((1+d\log R)^2)\) possible pairs \(U,D\). Thus the total extra
proportion is \(O(R^{-\xi d/2})\). The same
[branching argument](Dec30SCritJet.md#surviving-the-tests)
gives a surviving \(t\), even a full-dimensional set on taking
the union over large \(R\).

For the chosen \(t\) we have the two consequences
\[
 \begin{aligned}
  j\equiv mt\bmod B,\quad (m,j)\ne(0,0)
       &\ \Longrightarrow\ \max(|m|,|j|)\gg\sqrt B,\\
  j\equiv mt,\ k\equiv m g(t)\bmod B,\quad (m,j,k)\ne0
       &\ \Longrightarrow\ \max(|m|,|j|,|k|)\gg B^{2/3}.           \tag{6}
 \end{aligned}
\]
The first is the planar test. For the second one can use the
mixed tests with \(G=1\), or directly the spatial line test at
\((s,0)\) of the jet proof. The latter gives minimum \(\gg B^{1/3}\)
in the tangent lattice \(x+t y+g(t)z\equiv0\bmod B\) by going down
to the nearest \(R\)-power. This lattice of determinant \(B\)
has three independent vectors of size \(O(B^{1/3})\) by packing.
Pair with those vectors, since every pairing with the gradient
line is divisible by \(B\).

## From hit counts to a height tail

For any power \(B\) of \(p\), dyadic \(U\ge1\) and real \(C\ge C_0\)
write \(N_B(U,C)\) for the number of \(G\in[U,2U)\) prime to \(p\)
with \(W(BG)>C\). Constants below can depend on the construction.
We first show
\[
           N_B(U,C)\ll U C^{-3}(UC^3)^\xi .                       \tag{7}
\]
By the [planar and spatial rounding estimates](Dec30SCritJet.md#returning-to-integer-triples),
every failure has
\[
             U C^3\ll\sqrt B
\]
and gives integers \(m,j,k\), nonzero as a triple, with
\[
 j\equiv mt,\quad k\equiv Gm g(t)\bmod B,\qquad
            \max(G|m|,G|j|,|k|)\le K(BG)^{2/3}/C                 \tag{8}
\]
for a fixed \(K\). Indeed a short nonzero gradient vector
is necessary for a large affine minimum, by transference, and
its transformed coordinates are \((Gm,Gj,k)\).
If \(m=j=0\), then \(|k|\ge B\), excluded by the displayed
bounds for \(C_0\) large.

Let \(a=(m,B)\) and divide all three entries and \(B\) by \(a\),
giving primed variables. The new congruences have the same form
and the size bound holds with \(C'=Ca^{1/3}\) in place of \(C\).
The first bound in (6) gives
\[
                       U(C')^3\ll\sqrt{B'} .
\]
In particular \(B'>1\) once \(C_0\) is sufficiently large, so
\(p\nmid m'\). Take the largest \(B''=R^s\le B'\). With a fixed
large constant \(K_1\) and \(C_0\ge 2K_1\), choose a dyadic
\(D\in[C'/(2K_1),C'/K_1]\). Choose \(K_1\) large enough in terms
of \(R,K\) and the last displayed bound that
\[
                  U D^3\le\sqrt{B''}/R,\qquad
                  K (B')^{2/3}/C'< (B'')^{2/3}/D .
\]
This gives \(s\ge2d\) and a hit (5) at \(B''\). Thus for each
fixed possible value of \(a\) the number is at most
\[
       R^{\xi d}UD^{-3}
                  \ll U C^{-3}a^{-1}(UC^3a)^\xi .
\]
Summing over powers \(a\) of the fixed prime proves (7).

## A uniform improvement for larger multipliers

When \(U\ge B^{3/8}\), we claim the stronger
\[
                         N_B(U,C)\ll U C^{-3}.                    \tag{9}
\]
The argument uses (6) alone. By (8) and \(UC^3\ll\sqrt B\) we
need only pairs \((m,j)\ne(0,0)\) in the planar lattice of size
at most \(H_1\), and then multipliers with small fractional part,
where for a fixed sufficiently large \(K_2\),
\[
 \begin{gathered}
    H_1=K_2 B^{2/3}U^{-1/3}/C,\qquad
    \Delta=K_2 U^{2/3}B^{-1/3}/C,\\
    \|G\theta\|_{\mathbb R/\mathbb Z}\le\Delta,\qquad
    \theta=z/B,\quad z\equiv m g(t)\bmod B .
 \end{gathered}
\]
Here \(\Delta<1/10\) by increasing \(C_0\).
There are \(O(H_1^2/B)\) pairs by planar packing, including the
case where the box contains no nonzero pair.

Fix a pair. For \(1\le h\le L=\lfloor1/(4\Delta)\rfloor\), we have
\(hH_1\ll B/U\le B^{5/8}\). Applying the second bound of (6) to
\((hm,hj,\text{least residue of }hz\bmod B)\) gives
\[
                  \|h\theta\|_{\mathbb R/\mathbb Z}\gg B^{-1/3}
\]
for large \(B\). Thus the points \(h\theta\bmod1\), \(0\le h\le L\),
are separated by this amount. For bounded \(B\), the original
bound \(UC^3\ll\sqrt B\) permits absorption by increasing \(C_0\).

On \(\|x\|_{\mathbb R/\mathbb Z}\le\Delta\) the function
\(L^{-1}|\sum_{j=1}^L\exp(2\pi i jx)|^2\) is \(\gg L\), since
the phases span at most a quarter circle. Expand the square and
sum geometric series on \([U,2U)\), using the separation to bound
the sum of the reciprocal distances. The number of possible
multipliers is
\[
     \ll L^{-1}\left(U+\sum_{1\le h<L}
                       \|h\theta\|_{\mathbb R/\mathbb Z}^{-1}\right)
     \ll \Delta (U+B^{1/3}\log(2L))
     \ll \Delta U .
\]
Here \(L\ll\sqrt B/U\) by the bound on \(UC^3\).
Multiplying by \(O(H_1^2/B)\) now proves (9).

## Summation

When \(U<B^{3/8}\) and \(C\ge B^{1/100}\), use
\((UC^3)^\xi\ll B^{\xi/2}\le C^{50\xi}\) in (7).
Together with (9), these ranges contribute at most
\[
  \ll C^{-3+50\xi}\sum_{B=p^e}\min(X/B,\sqrt B/C^3)
      \ll C^{-5+50\xi}X^{1/3}
\]
on summing dyadic \(U\) and then splitting at \(B=C^2X^{2/3}\).
The remaining range \(U<B^{3/8},\ C<B^{1/100}\) has the trivial
bound, after multiplying by \(C^5\),
\[
         \ll\sum_{B=p^e} B^{1/20}\min(B^{3/8},X/B)
             \ll X^{17/55}=o(X^{1/3}).
\]
The split here is at \(B=X^{8/11}\).
This proves (1), and also (4), since for fixed \(C\) the range
\(C\ge B^{1/100}\) has only bounded \(B\) with bounded possible
\(G\) among failures. Taking \(\epsilon<5-r\) and summing (1)
over dyadic \(C\ge C_0\) proves (2).

## The fifth power obstruction

Suppose now that \(n\) is unrepresented, but \(E_C(X)=O(X^{1/3})\)
for at least one \(C>0\). The
[endpoint characterization](Dec30SCritEndpoint.md) gives one
center \(P=A/p^d\), of height \(H\), and the local point at its
single pole is tangent. The estimates below apply to any such
nonintegral single-pole center at a noncube, independently of the
characterization.

Use the notation of [the uniform price estimate](Dec30SCritUniform.md).
In particular \(B=p^e\), \(N=L^3\sqrt B\), \(L^2\gg_n H^2\).
At each \(e\) fix one projected pair as in (3) of that note,
with its associated \(\theta=\theta_e\) and \(\gamma=\gamma_e\).
For integers \(G\le N\) prime to \(3np\), and every fixed positive
integer \(b\), success \(W(BG)\le C\), \(C\ge1\), implies
\[
 \left\|\frac{b\gamma\overline G}{p^d B^2}\right\|_{\mathbb R/\mathbb Z}
 \le K_n C\big(\|bG\theta\|_{\mathbb R/\mathbb Z}+bG/N\big)(N/G)^{2/3}
                                                                    \tag{10}
\]
for sufficiently large \(e\), with \(K_n\) independent of \(C\)
and of the center. This is the linear dependence on \(C+1\) in
the derivation of (6) there. The left phase has the inverse sum
cancellation against arbitrary linear twists proved there.

There are two alternatives.

* Suppose \(N\|b\theta\|_{\mathbb R/\mathbb Z}\) is bounded along
  a subsequence for some fixed \(b>0\). Take
  \(G/N\in[cC^{-3},2cC^{-3}]\) for sufficiently small fixed \(c\)
  depending on that bound, \(b,n\). The right side of (10) is
  below \(1/6\). For each fixed \(C\) the cosine argument gives
  \(\gg_{\rm row} C^{-3}N\) failures along this subsequence.
  The coefficient is independent of \(C\), since the coprimality
  density is fixed and the error \(o(N)\) tends to zero with \(e\)
  for each fixed \(C\). With \(X=2c C^{-3}BN\) this gives
  \(\limsup_X E_C(X)/X^{1/3}\gg_{\rm row} C^{-2}\).
* Otherwise \(N\|b\theta\|_{\mathbb R/\mathbb Z}\to\infty\) for
  every fixed \(b>0\). Take \(b=1\) in (10) and again restrict to
  \(G/N\in[c C^{-3},2c C^{-3}]\). Use the weight
  \[
             w(G\theta)=\max(0,1-\|G\theta\|_{\mathbb R/\mathbb Z}
                                             /(c' C^{-3})).
  \]
  Take \(c\) small and then \(c'\) small depending only on \(n\).
  The right side of (10) is below \(1/6\) throughout the support.
  The weight integral is \(c'C^{-3}\), and for fixed \(C\)
  geometric summation and trigonometric approximation give a total
  weight \(\gg_n C^{-6}N\) for all large \(e\). Here the density
  of \((G,3np)=1\) is bounded below in terms of \(n\) alone.
  The weighted cosine sum for the left phase is \(o(N)\), so we
  have \(\gg_n C^{-6}N\) failures. With the same
  \(X=2c C^{-3}BN\) we obtain
  \[
       \limsup_X E_C(X)/X^{1/3}\gg_n L^2 C^{-5},\qquad
       \liminf_X E_C(X)/X^{1/3}\gg_n L^2 p^{-1/2} C^{-5}.          \tag{11}
  \]
  The latter estimate uses the largest \(B\) with
  \(2c C^{-3}BN\le X\), exactly as in the uniform price estimate.

Both alternatives imply (3). If (2) held with \(r=5\), it would
give \(E_C(X)\ll X^{1/3}(C-C_0)^{-5}\) at every \(C>C_0\).
This provides the initial endpoint hypothesis and excludes the
first alternative. In the second, take the thresholds
\(C_j=2^j(2C_0)\), \(1\le j\le m\). For any \(w\ge0\) we have
\[
       \sum_{j=1}^m C_j^5\,\mathbf 1_{\{w>C_j\}}
                         \ll (w-C_0)_+^5
\]
by geometric summation. Sum over \(w=W(q),\ q\le X\), divide by
\(X^{1/3}\) and take the liminf. The left side is
\(\gg_n mL^2/\sqrt p\) by the liminf in (11), whereas (2) bounds
the right side independently of \(m\). This is impossible.
The converse uses a constant solution and a sufficiently large
fixed \(C_0\), proving the stated criterion.
