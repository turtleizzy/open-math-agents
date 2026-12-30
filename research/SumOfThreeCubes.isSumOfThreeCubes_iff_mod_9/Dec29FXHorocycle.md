# Simultaneous short approximations in a two-parameter progression

The estimate below uses only single-factor mixing and single-factor
equidistribution on the modular surface. The higher correlations are
for pairwise nonparallel linear forms on a two-torus. The set of
forms can be large compared with a fixed power of \(\log T\).

Write \(X=\mathrm{SL}_2(\mathbb R)/\mathrm{SL}_2(\mathbb Z)\),
with Haar probability \(\mu\), and use
\[
    a_T=\operatorname{diag}(T,T^{-1}),\qquad
    u(y)=\left(\begin{matrix}1&y\\0&1\end{matrix}\right),\qquad
    x_0=\mathbb Z^2,\qquad T\ge2.
\]
All torus integrals below have Haar probability measure.
Use the sum of sup norms of a smooth function and its first
derivatives under a fixed basis of the Lie algebra as the norm \(S\).

## Joint equidistribution

For each fixed \(r\ge1\), integer row vectors
\(w_i\in\mathbb Z^2\setminus\{0\}\), pairwise nonparallel, with
\(|w_i|\le Z,\ Z\ge2\), and smooth functions \(f_i\) of finite norm,
we have
\[
 \left|\int_{\mathbb T^2}\prod_{i=1}^r
              f_i(a_T u(w_i z)x_0)\,dz-\prod_i\mu(f_i)\right|
               \ll_r T^{-\sigma_r} Z^{C_r}\prod_i S(f_i)                   \tag{1}
\]
for some \(\sigma_r,C_r>0\).

We use [Ubis, Lemmas 2.1 and 2.2](https://arxiv.org/pdf/1601.08020#page=5),
with a fixed positive spectral gap for the modular surface.
Their single-factor consequences, for some \(\sigma>0\), are
\[
 \begin{split}
 |\mu(f\cdot (g\circ u(y)))-\mu(f)\mu(g)|
       &\ll (1+|y|)^{-\sigma} S(f)S(g),\\
 \left|\int_{\mathbb T} f(a_T u(y)x_0)\,dy-\mu(f)\right|
       &\ll T^{-\sigma} S(f).
 \end{split}
\]
The second uses a smooth compactly supported partition of unity
under integer translates, since the integrand is periodic. Interchange
upper and lower unipotents by the integral quarter turn if needed.

Normalize each \(S(f_i)\le1\). The second estimate gives (1) for
\(r=1\), since each nonzero integer form sends Haar probability
to Haar probability. For the induction, expand each function as
its mean plus a mean-zero function. Lower-order products use
induction and the constants can depend on \(r\). It suffices to
treat the product when every factor has mean zero.
Take \(v\) the integral rotation by a right angle of \(w_r\), viewed
as a column, and use the translations of \(z\) by
\(s v/T^2,\ 0\le s\le L\), where \(L\ge2\). The last factor stays
fixed. The \(i\)-th other argument is multiplied on the left by
\(u(c_i s)\), with \(c_i=w_i v\) a nonzero integer of size at most
\(2 Z^2\). Average over \(s\) and apply Cauchy–Schwarz to drop
the last factor. The square of the original integral is bounded
by the average over \(s,s'\in[0,L]\) of the \((r-1)\)-fold
integral with functions
\[
             (f_i\circ u(c_i s))\,
                       \overline{(f_i\circ u(c_i s'))}.
\]
Their norms are \(O((1+Z^2 L)^2)\), by conjugating Lie algebra
directions. Their means are \(O((1+|s-s'|)^{-\sigma})\) by the
first estimate. By induction the square is
\[
        \ll_r L^{-\min(\sigma/2,1/2)}
                    +T^{-\sigma_{r-1}} Z^{C'_r} L^{2(r-1)} .
\]
Taking \(L=2 T^{\sigma_{r-1}/(4r)}\) proves (1).

## A concentration estimate

Let \(h\ge2\) tend to infinity. Write \(B=p^h\) for fixed
\(p\ge5\), \(P=p^{\lfloor\delta h\rfloor}\), with
\(0<\delta\le\delta_0\), where \(\delta_0\) is sufficiently small.
In the estimates here we first fix \(\delta\) and let \(h\) grow.
Let \(C\ge1\) be fixed. Take
\[
          h^{-1}\le H\le P^{1/1000},\qquad U\ge1,\qquad
          S_0=\sqrt B,\qquad \eta=H U^2/S_0.
\]
For all \(z\in\mathbb T^2\) except a set of measure at most \(P^{-6}\),
the following bound holds simultaneously for every real matrix
\(M\) of determinant one and entries of size \(\le Ch\).
The number of nonzero integer rows \(v\) with
\[
    |vM|\le H\sqrt P,\qquad
    \text{some }1\le G\le 2U\text{ satisfies }
                   \|G v z\|_{\mathbb T}\le4 U H/S_0                        \tag{2}
\]
is
\[
                          \ll_C \eta P H^2+P^{99/100}.                      \tag{3}
\]
The threshold on \(h\) can depend on \(C,p,\delta\), but the
constant in (3) does not depend on \(\delta\).

Here are details. Set \(T=(S_0/H)^{1/2}\). For (2) the lattice
\(a_T u(vz)x_0\) has a nonzero vector of Euclidean length at most
\(5\sqrt\eta\), using the column with second entry \(G\) and
first entry a nearest integer to \(-Gvz\).
Take a smooth \(0\le f\le1\) on \(X\), equal to one on lattices
with such a short vector, zero unless a nonzero vector has length
\(\le 20\sqrt\eta\), with \(S(f)=O(1)\) independently of \(\eta\).
For example convolve the indicator at radius \(10\sqrt\eta\)
with a fixed smooth probability density on the group supported
where the operator norms of a matrix and its inverse are below two.
Differentiating the density gives the norm bound.
We have \(\mu(f)\ll\eta\). Indeed apply the single-factor
equidistribution estimate at \(T'\to\infty\). On the period,
a short vector requires a nonzero second entry of size
\(\le20 T'\sqrt\eta\) for large \(T'\), and each such entry
imposes a condition of measure \(\le40\sqrt\eta/T'\).

Every row under consideration has \(|v|\le 2 Ch H\sqrt P\).
Round \(M\) on a grid of mesh \(h^{-3}\), giving \(O_C(h^{16})\)
matrices \(M'\) with determinants at least \(1/2\) for large \(h\).
The allowed rows satisfy \(|vM'|\le2H\sqrt P\). Each of these
enlarged domains has \(O_C(PH^2)\) integer rows: unit squares
about the rows map inside a square of radius \(2H\sqrt P+O_C(h)\),
and \(H\sqrt P\gg h\) for large \(h\). The enlarged domains lie
in \(|v|\le P^{503/1000}\) for large \(h\).

Write \(v=\pm d w\) with \(d>0\) and \(w\) a primitive row
of chosen sign. Rows with \(d>P^{1/50}\) cost at most
\[
                     O(P^{1006/1000}\textstyle\sum_{d>P^{1/50}}d^{-2})
                         =O(P^{986/1000}).
\]
For each smaller \(d\) and one enlarged domain, let \(\mathcal W\)
be the selected primitive rows \(w\). We can count both signs by
twice the upper bound for one sign since (2) is symmetric.
Put \(f_0=f-\mu(f)\). We claim
\[
         \int_{\mathbb T^2}\left|\sum_{w\in\mathcal W}
              f_0(a_T u(d w z)x_0)\right|^{16} dz
             \ll |\mathcal W|^8+|\mathcal W|^{16} P^{-40}.                  \tag{4}
\]
In the expansion, the tuples in which every row repeats cost
\(O(|\mathcal W|^8)\). Group equal rows in any remaining tuple
and apply (1) with \(r\le16\) to the powers of \(f_0\).
At least one factor has mean zero, and the norms are bounded
by an absolute constant. We can take the error to be \(O(P^{-40})\)
because \(T\ge B^{1/5}\), \(Z\le P\), on choosing \(\delta_0\)
small enough for the finitely many exponents in (1).
This proves (4).

Since \(|\mathcal W|\ll P^{1006/1000}\), the centered sum
exceeds \(P^{96/100}\) in absolute value on a set of measure
\(O(P^{-7.3})\). A union over \(d\le P^{1/50}\) and the grid
costs at most \(P^{-6}\) for large \(h\). Summing the errors
over these \(d\), adding the large-\(d\) estimate, and bounding
the uncentered contribution by \(\mu(f)\) times the total
number of rows proves (3).

Only (1) uses the external mixing estimates. No assumption about
Vojta's inequality or about the arithmetic origin of \(z\) is
made here. Applying (3) to a discrete list of \(z\)'s will require
separate control of their clustering.


## Lean coverage

[HorocycleMoment](Dec29FXHorocycleMoment.lean) verifies the finite
moment inequality behind (4), with general order \(2k\).
Given a linear averaging functional on real functions, upper bound
one for the joint averages and upper bound \(e\ge0\) on the
averages with a singleton direction, it gives
\(N^k k^{2k}+N^{2k}e\) for \(N\) tests.
On the modular surface only a finite-dimensional span of bounded
smooth tests and their products is relevant, so the integration
functional there can be extended linearly if needed. The mixing
input, induction for (1), choice of tests and concentration estimate
are on paper.
