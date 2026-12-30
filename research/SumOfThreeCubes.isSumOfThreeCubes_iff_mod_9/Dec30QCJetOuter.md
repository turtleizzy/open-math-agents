# Twenty-seven on neighboring faces, and a lower bound of 84

Take a nonconstant triple of polynomials over the rationals, integral
at three at some rational argument. Suppose the sum of their cubes
has degree at most one, with 3-adic valuation one at the given argument.
Then the maximum coordinate degree is **at least 84**.

There is also a support restriction independent of the degree. Normalize
and label as in the [earlier bound of 72](Dec29WildNine.md). Write
\[
 x^3+y^3+z^3=3(c+\epsilon T),\qquad
 U=x+y,\quad D=(x-y)/2,\quad S=x+y+z
\]
where the argument is zero, \(c\) is a 3-adic unit and
\(\epsilon\in\{0,1\}\). Write \(v(3)=1\) and
\(v_\rho(g)=\min_i(v(g_i)+i\rho)\). A term attaining the
minimum is called active. Let \(r\) be the least weight at which all
three coordinates are integral. We have \(r>1/2\), after freely
rescaling the parameter in the constant case.

**Support theorem.** At every rational weight \(1/2\le\rho<r\)
such that \(-1/2<v_\rho(D)<0\) and \(v_\rho(U)=0\), all active
exponents of \(D\) are multiples of **27** and all active exponents
of \(U\) are multiples of **9**. In the constant case the lower
bound on \(\rho\) is unnecessary.

These statements concern polynomial formulas. They say nothing about
the size of an isolated integral solution. The arguments are on paper,
with the scope of the Lean checks specified below.

## A valuation derivative

By the [opposite pair argument](polynomial_boundary_reduction.md)
and the common labeling in [the degree proof](Dec29WildNine.md),
write
\[
 v_\rho(D)=-k,\quad v_\rho(U)=-l,\quad 0\le l<k,\quad
 v_\rho(S)=s=(1-2k-l)/3
\]
at the outer weights under consideration. Indeed the two minimum
coordinates are \(x,y\), with opposite initial forms. The constant
of \(U\) is a unit. The valuation of \(S\) follows by comparing the
first two terms of
\[
 S^3+3UD^2-3U^3/4+3U^2 S-3US^2=3(c+\epsilon T).                  \tag{1}
\]
Here \(U,S\) both have valuation strictly greater than \(-k\).
The argument in this section works whenever \(0<k-l<1/2\), in
particular \(s>-l\).

Let \(M,P\) be the initial polynomials of \(D,U\), respectively,
after substituting \(T=3^\rho t\), scaling each minimum to zero,
and reducing the coefficients modulo the maximal ideal. Then
\[
 \begin{cases}
 M\mid P^3+\bar c & (l=0),\\
 M\mid P^3         & (l>0).
 \end{cases}                                                       \tag{2}
\]
In particular \(M,P\) are coprime in the first case.

Here is the precision argument. For \(f\in\mathbb Q_3[T]\) replace
each nonzero coefficient \(3^e u\) of \(T^i\) by its first digit
\(\bar u q^e\), keeping \(T^i\). Write \(f_*\) for the result
in \(\mathbb F_3[q,q^{-1},T]\), assigning \(q\) weight one and
\(T\) weight \(\rho\). All terms retained in (1) have weight at
least \(1-2k-l\). Through weight \(1-3l\) we have
\[
 S_*^3+q(U_* D_*^2-U_*^3-\bar c)=0.
\]
Indeed the last two terms on the left in (1) have higher weight,
as does the moving term on the right. The interval of weights has
length \(2(k-l)<1\). Thus later digits, mixed terms in the
expansion of a cube and carries cannot enter the comparison.
For each fixed exponent of \(T\), two distinct exponents of \(q\)
give weights differing by at least one.

Apply \(E=q\,d/dq\), which preserves the cutoff. It kills cubes and
gives, through weight \(-3l\),
\[
 D_*\big((U_*+EU_*)D_*+2U_* ED_*\big)=U_*^3+\bar c .
\]
The initial form of a product is the product of initial forms. If
the right side at the cutoff vanishes, (2) is immediate. Otherwise
take initial forms and specialize \(q=1\), proving (2).
[Derivative identity and coprimality](Dec30QCJetEuler.lean)

## Compressing once

For \(f=\sum f_i T^i\) put \(f^\flat(V)=\sum f_{3i} V^i\).
The terms omitted in \(f^\flat(T^3)\) have weights at least
\[
 D:\ -k+\delta,\qquad U:\ -l+\delta,\qquad
 S:\ \min(1-k,\delta-l)
\]
when \(k-l<1/2\), with \(\delta=\min(1,\rho)\) for the linear
case and \(\delta=1\) for the constant case. These follow from
[the pair norm estimates](Dec29WildNine.md#projecting-to-degrees-divisible-by-three)
and \(2S-U=(x+z)-(-y-z)\), of valuation \(-l\). In particular
the active exponents of all three are preserved when \(k\le1/2\).

For the support theorem suppose \(0<k<1/2,\ l=0\). Then
\(s=(1-2k)/3>0\). Equation (1) remains valid for the three
compressed polynomials through weight \(1+s\), with weight
\(3\rho\) on \(V\) and the moving term removed. To see this,
keep only exponents divisible by three. A term with exactly
one omitted factor cannot survive. In \(3UD^2\), the remaining
errors have weight at least \(1+2\delta-2k\ge1+3s\).
In \(S^3\) the omitted part has weight at least \(1/2\), so its
cube has weight at least \(3/2\), and the mixed terms have the
extra factor three. The other products in (1) have the required
precision directly. Compare the
[algebraic compression lemma](Dec30QCJetAverage.lean).

Take \(\pi^b=3\) with \(b\) divisible by the denominators of all
weights. Substitute \(V=\pi^{3b\rho}Y\) and scale the three
polynomials to minimum zero. Denote the resulting polynomials by
\(D_1,U_1,S_1\), with reductions \(M_1,P_1,Q_1\) over
\(\mathbb F_3\). Thus \(M=M_1(t^3),\ P=P_1(t^3)\).
In particular \(M_1,P_1\) are coprime. Put
\(\beta=2k+s=(1+4k)/3<1\). After dividing (1) by \(3^{1-2k}\)
we obtain through depth \(\beta\)
\[
 S_1^3+U_1D_1^2-\pi^{2bk} U_1^3/4
            +\pi^{b\beta} U_1^2 S_1=\pi^{2bk}c .                 \tag{3}
\]
The coefficient ring here has characteristic three. Reduction gives
\(Q_1^3=-P_1 M_1^2\), so by unique factorization
\(M_1=A^3,\ P_1=B^3,\ Q_1=-BA^2\) for coprime \(A,B\).
In particular \(P_1'=0\).

Differentiate (3) in \(Y\). The derivative of \(U_1 D_1^2\)
is divisible by \(D_1\) and starts no earlier than depth \(\beta\).
Since \(D_1\) has nonzero reduction, its cofactor starts no earlier
than the same depth by multiplicativity. Removing \(\pi^{b\beta}\)
and reducing therefore gives
\[
                         M_1\mid P_1^2 Q_1'.                       \tag{4}
\]
This is the [normalized derivative step](Dec30QCJetTrim.lean).
Coprimality and \(Q_1=-BA^2\) now give
\(A^2\mid BA'-AB'\), hence \(A\mid A'\), forcing \(A'=0\)
by degree. Also \(A\mid B'\). In particular \(M_1\) is a ninth
power. Replacing \(Y\) by \(t^3\) proves the support theorem.
[Ninth powers without any degree comparison](Dec30QCJetPower.lean)
If \(\deg P_1\le\deg M_1\), the argument also gives \(B'=0\)
and \(P_1\) is a ninth power. See also the
[coprime and degree tests](Dec30QCJetRam.lean).

## The first tie through degree 83

Suppose all degrees are at most 83. The first face, at \(r\),
has denominator divisible by 27 by
[the earlier argument](Dec29WildNine.md). Its largest active
degree cannot be 81. Indeed the projected polynomials at weight
\(3r\) have degree at most 27 and the cube identity is valid
modulo terms of valuation at least \(3/2\), by the norm estimate
at \(r\). The [full-face descent](Dec30QCJet.md#the-precision-and-the-descent)
then applies to the projected polynomials. Two pair sums have unit
leading terms, and the pairwise coprime reductions stay coprime upon
compression, since substitution by \(t^3\) preserves nonconstant
common factors. This contradicts the descent.

Thus the first active degree is \(27h\), \(h=1,2\).
Write \(r=A/(27h)\) without requiring lowest terms. In the projected
variable the degree bound is now 27. The
[small-shape and coefficient argument](Dec26Wild.md#two-small-shapes)
still gives
\[
   A\equiv5\bmod9,\qquad
   \overline{D^\flat}=\lambda Y^{9h},\qquad
   [Y^{11h}]D^\flat\text{ has weight }1/9,\quad\lambda\ne0
\]
where the bar denotes the first face after scaling.
Here is the check of the one changed degree estimate. In that
argument for \(h=2\) the order-one correction satisfies
\(d_1=\kappa^{-1}d e_1\), so \(\deg e_1\le9\).
Every exponent \(i\) of \(e_1\) is odd and \(2\bmod3\) by
\(Ai\equiv1\bmod18,\ A\equiv2\bmod3\). Hence \(i=5\).
This recovers the previous bound on \(\deg e_1\), and the rest
of the argument through order \(4h\) is unchanged. Projection is
valid to that precision as \(4/9<1/2\).

Decrease \(\rho\) from \(r\) to the first new tie in \(D\).
It occurs by \(r-1/(54h)\ge1/2\) by the compulsory term just
found. The norm estimate preserves the active terms of \(D\).
Write \(9h+j\) for a new projected exponent and \(k_0/(9h)\)
for its weight at the first face. We have
\[
 j+9h\le27,\qquad 0<2k_0\le j,\qquad
 k_0\equiv5j\bmod9,\qquad k=k_0/j,\qquad 3\rho=(A-k)/(9h).
\]
Thus either \(2k_0=j\) or \(h=1\) and
\[
                    (j,k_0)=(11,1),(13,2),(15,3),(17,4).         \tag{5}
\]
Indeed \(j-2k_0\) is a nonnegative multiple of nine at most
sixteen. Write \(q\) for the reduced denominator of \(3\rho\),
and \(v=q l\). The estimates above apply also at \(k=1/2\)
for preserving the active terms. At that endpoint the bound
on the discarded terms of \(S\) follows in the same way, using
\(s\ge-l\) and replacing equality for \(v_\rho(2S-U)\) by the
lower bound \(-l\). Thus \(v,qs\) are integers, and
\[
                 0\le v<qk,\qquad 3\mid q-2qk-v.                 \tag{6}
\]

For (5), \(q=j\), since \(3\rho\) is an integer plus
\((j+1)/(2j)\). By (6) either \(v=0\) or
\((j,k_0,v)=(17,4,3)\). In the former case the support theorem
requires \(9\mid j\), impossible. In the latter, any active
exponent \(e\) of \(U^\flat\) has \(e+6\equiv0\bmod17\),
so \(e=11\) is the only possibility through degree 27.
Thus \(P\) is a monomial, whereas \(M\) has at least two terms.
This contradicts the second part of (2).
[Arithmetic of the ties](Dec30QCJetTies.lean)

At the endpoint \(k=1/2\), \(q=2h\), hence \(v=0\) by (6).
As above we have \(Q_1^3=-P_1 M_1^2\) by the leading terms
of (1). The smallest exponent of \(M_1\) is \(9h\), and
\(11h\) occurs. Thus \(M_1\) has a nonzero root of multiplicity
prime to three over the algebraic closure of the residue field.
Both \(P_1,Q_1\) vanish there.

Pass to a finite unramified extension containing that residue root,
then adjoin a \(q\)-th root of three. The root lifts to a zero of
the rescaled \(D^\flat\) over an extension of degree prime to
three. Indeed the roots in that residue disk have total multiplicity
equal to the indicated multiplicity, by the Newton polygon after
translation, so some irreducible factor has degree prime to three.
Write \(V\) for the corresponding argument of \(D^\flat\)
before rescaling. Take any \(T\) with \(T^3=V\).
The bounds on omitted terms now give
\(v_3(D(T))\ge0,\ v_3(U(T)),v_3(S(T))>0\).
Equation (1) forces \(v_3(S(T))=1/3\). But
\(S(T)-S^\flat(V)\) has valuation at least \(1/2\), and
\(S^\flat(V)\) belongs to the field before the last cube root.
Its ramification index is prime to three. This contradiction
finishes the proof.

## Verification scope

The modules below, with common prefix `Dec30QCJet`, depend only
on Mathlib and earlier entries in the list.

`Euler Average Trim Ram Power Ties`

The named statements were checked in Lean 4.33.1 with only
`propext`, `Classical.choice` and `Quot.sound`. They verify
algebraic identities, differential implications and the numerical
tie analysis. Application of valuations, factorization, the
projection bounds and the combined degree theorem are on paper.
