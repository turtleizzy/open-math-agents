# Short congruences with a nested sequence of cube moduli

Write \(F(x,y,z)=x^3+y^3+z^3\). A short representation modulo \(q\) at
height \(O(q^{1/3})\) has a bounded integral quotient \((F-n)/q\).
The following construction works at that scale for moving moduli.
It gives **quotient one** throughout. It therefore also exhibits a
limitation of an exponent-only approach to the exact problem.

## Statement

Fix any integer \(n\not\equiv\pm4\pmod 9\). There are arbitrarily large
positive integers \(m\) and integers \(x,y,z\) such that
\[
 F(x,y,z)=n+m^3,\qquad
 \frac m{160}<-z<x<y<\frac{11m}{12}.                         \tag{1}
\]
The exact equality, strict inequalities and nesting are verified in
[Lean](Dec27CRTaxicab.lean), namespace
`ThreeCubesResearch.CubicReturn.Taxicab`, theorems
`nested` and `critical`. The supplementary gcd argument is on paper.
The gcd of each pair from \(x,y,z,m\) is bounded by a constant depending
only on \(n\). In fact each divides a fixed nonzero integer for the
chosen family.

One can take a strictly increasing sequence \(m_j\) in (1) with
\[
 m_{j+1}=m_j h_j,\qquad h_j>1,\quad (h_j,m_j)=1,
 \quad (x_{j+1},y_{j+1},z_{j+1})\equiv(x_j,y_j,z_j)\pmod{m_j^3}.
\]
Each new factor \(h_j\) can avoid an arbitrary prescribed finite set of
primes, including all divisors of the bounded pairwise gcds.
This assertion allows the finite set to depend on the earlier terms.
The construction does not allow prescribing the entire modulus.

## The six certificates

For integer vectors of length four write \([a,b,c]=\sum_i a_i b_i c_i\)
and \(G(a)=[a,a,a]\). The [integer certificate](Dec27CRTaxicabCheck.py)
lists six pairs \(W,V\) with
\[
 G(W)=[W,W,V]=0,\quad B=[W,V,V]\ne0.
\]
It checks the signs used below and the following coverage. The entries
of the last column are the possible \(n\bmod18\) used for each row.

| \(W\) | \(B\) | \(G(V)\bmod 3\lvert B\rvert\) | classes |
|---|---:|---:|---|
| \((64,94,-1,-103)\) | \(-2\) | \(3\) | \(3,9,15\) |
| \((64,94,-1,-103)\) | \(-2\) | \(0\) | \(0,6,12\) |
| \((985,1158,-297,-1354)\) | \(6\) | \(17\) | \(1,17\) |
| \((185,207,-68,-246)\) | \(6\) | \(16\) | \(2,16\) |
| \((167,177,-50,-216)\) | \(6\) | \(10\) | \(8,10\) |
| \((552,662,-5,-771)\) | \(6\) | \(11\) | \(7,11\) |

[Lean certificates](Dec27CRTaxSeeds.lean) give the corresponding
signed choices of \(V,U\) directly. The first row, for example, uses \(V=(16,25,7,-27)\). The remaining
vectors are specified literally in the certificate, which uses only
integer operations. To find these data one can enumerate
\(a^3+b^3=c^3+d^3\) with \(0<c<a<b<d\) and take \(W=(a,b,-c,-d)\).
The form \([W,V,V]\) on the lattice \([W,W,V]=0\) is unchanged on
adding a multiple of \(W\). This gives an indefinite binary quadratic
form on the quotient lattice. Trying the convergents of its two real
roots gave the small values of \(B\). Only the displayed checks on
individual vectors are used in the proof.

## Pell variation

Let \(U\) have fourth entry zero, with the first three entries equal
to the cross product of the first three entries of
\((W_i^2)_i\) and \((W_iV_i)_i\). Put \(D=W_1W_2W_3W_4^3\).
The certificate checks \(D>0\) nonsquare and
\[
 [W,W,U]=[W,V,U]=0,\qquad [W,U,U]=-DB .
\]
Take \(r^2-Ds^2=1\) with \(r,s>0\), arbitrarily large and
\((r,s)\equiv(1,0)\pmod{3|B|}\). These solutions exist by
[the Pell lemma](CubicGapPell.lean). For \(\sigma,\tau\in\{1,-1\}\) put
\[
 T=\sigma rV+\tau sU,\qquad
 k=\frac{n-G(T)}{3B},\qquad A=T+kW .
\]
The row and the sign \(\sigma\) are chosen so that \(G(\sigma V)\equiv
n\pmod{3|B|}\). Then \(k\) is an integer. We have
\[
 [W,W,T]=0,\quad [W,T,T]=B,\quad G(A)=G(T)+3kB=n .
\]

To see why the sign can be chosen to make \(k\) large and positive,
put
\[
 a=D G(V)+3[V,U,U],\qquad b=3D[V,V,U]+G(U).
\]
As \(s\to\infty\), \(r/s\to\sqrt D\), so
\(G(T)/s^3\to\sigma\sqrt D\, a+\tau b\). The certificate checks
\(Da^2\ne b^2\). Thus the sign of the limit is the sign of
\(\sigma a\) when \(Da^2>b^2\), and of \(\tau b\) otherwise. The
listed classes all have choices with the sign opposite to \(B\).
Consequently \(k\asymp s^3\) and
\[
 (x,y,z,-m)=A=kW+O(k^{1/3}).
\]
The strict inequalities in (1) now follow from those for each \(W\).

## Divisibility and coherence

The vector \(A\) still satisfies \([W,W,A]=0\), \([W,A,A]=B\).
Let \(h\) divide any two coordinates of \(A\). Write \(u,v\) for
the complementary coordinates and \(e,f\) for the corresponding
entries of \(W\). Then modulo \(h\)
\[
 e^2u+f^2v=0,\quad eu^2+fv^2=B,\quad u^3+v^3=n.
\]
Hence \(f^3B=e(e^3+f^3)u^2\) and
\(f^6 n=(f^6-e^6)u^3\) modulo \(h\). Elimination gives
\[
 h\mid f^9(e^3+f^3)^2
 \big(e^3f^3(e^3+f^3)n^2-(f^3-e^3)^2 B^3\big).
\]
The right side is nonzero for every integer \(n\). The certificate
checks this by ruling out a nonnegative integral square for the ratio
\((f^3-e^3)^2B^3/(e^3 f^3(e^3+f^3))\).

Given a previous solution with parameter \(m\), let \(L\) be any
positive integer. Multiply its \(r+s\sqrt D\) by an arbitrarily large
positive Pell solution congruent to \(1+0\sqrt D\) modulo
\(3|B| L m^3\). The new \(r,s\) have the same residues at this modulus,
so \(T\) and \(G(T)\) do as well. Thus \(k'\equiv k\bmod Lm^3\), and
\(A'\equiv A\bmod Lm^3\). We can take \(m'>m\). Then
\(m'/m\equiv1\bmod Lm^2\), giving the asserted sequence. For each new
factor take \(L\) divisible by all primes to be avoided.

The fixed-prime [9/19 result](Dec27CRGreedy.lean) and (1) have different
quantifiers. In (1) even mutual compatibility and the height exponent
\(1/3\) leave \(F-n\) nonzero. The full three-cubes problem still
requires \(F=n\).
