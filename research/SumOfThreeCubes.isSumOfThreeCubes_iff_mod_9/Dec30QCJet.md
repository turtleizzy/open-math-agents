# No full first face at valuation one, in any degree

Write \(v=v_3,\ v(3)=1\), and \(v_r(f)=\min_i(v(f_i)+ir)\).
Let \(x,y,z\in\mathbb Q_3[T]\) have integral constants and put
\(F=x^3+y^3+z^3\), \(F(0)=3c\) with \(v(c)=0\).
For a nonconstant triple let \(r\) be the least weight with
\(v_r(x),v_r(y),v_r(z)\ge0\), and let \(d>0\) be the largest
exponent of weight zero among these three polynomials.

**Theorem.** If \(v_r(F-3c)\ge3/2\), there is a coefficient \(a_i\) in
one of the coordinates with
\[
                    i>d,\qquad 0<v(a_i)+ir<1/2.                 \tag{1}
\]
In particular no first face can reach the full degree when
\(F=3c\) or \(F=3(c+T)\). This applies in all degrees and is
independent of the [degree bound of 72](Dec29WildNine.md).
It leaves open a polynomial construction with several faces and
the integral existence problem at a single level.

For the linear assertion it suffices to show \(r\ge1/2\).
Otherwise substitute \(T=\sqrt3\,t\) and write each coordinate
as \(x_0+\sqrt3\,X\) and similarly for \(y,z\), with integral
coefficients in the extension. All three constants are units by
cubes modulo nine. Subtract the constant identity and divide by
\(3\sqrt3\). Reduction modulo the maximal ideal gives
\(t=L+L^3\), where \(L=\bar X+\bar Y+\bar Z\). This is impossible
by degree.

## The residue calculation

Write \(r=a/b\) in lowest terms with \(b>0\), take a scalar
\(\pi\) with \(\pi^{6b}=3\), and substitute \(T=\pi^{6a}t\).
All polynomials are now integral over \(\mathcal O=\mathbb Z_3[\pi]\).
Return to \(x,y,z\) for their names and put
\[
 A=x+z,\quad B=y+z,\quad G=x+y,\quad S=x+y+z.
\]
The identity \(S^3=F+3ABG\) gives \(v(S)\ge1/3\) coefficientwise.
The three pair sums reduce modulo the maximal ideal to polynomials
in \(w=t^b\). Their reductions are nonzero since each has unit
constant, by cubes modulo nine. They sum to zero, and all coordinates
can be recovered by taking signed half-sums. Thus at least two pair
sums, say \(A,B\) after permutation, have reduced degree \(d\) in \(t\).

In the reduction of \(L=S/\pi^{2b}\), a surviving exponent \(i\)
must satisfy \(ai\equiv b/3\bmod b\). There is such an exponent,
since otherwise the product of the three reduced pair sums would be
constant. Thus \(3\mid b\), and all the surviving exponents are
congruent to \(jb/3\bmod b\) for a single \(j\in\{1,2\}\).
Consequently the product of the reductions, viewed in \(w\), is
\[
                      w^j H(w)^3-\bar c .                      \tag{2}
\]
It is squarefree since multiplying its derivative by \(w\) gives
\(j w^j H(w)^3\). The three factors are pairwise coprime and remain
so upon substituting \(w=t^b\).
[Jet.coprime_frame](Dec30QCJetResidue.lean)

## The precision and the descent

Work in \(R=\mathcal O/(\pi^{9b})\), of characteristic nine.
There are two key facts about this choice.

* The kernel of multiplication by three consists of multiples of
  \(\pi^{3b}\). Thus any polynomial in that kernel has zero cube.
* Changing a polynomial by such a multiple preserves its cube,
  by the binomial formula.

If (1) fails, truncate the coordinates above \(d\). This preserves
the cubic identity \(F=3c\) over \(R\) and divisibility of \(S\)
by \(\pi^{2b}\). It makes the leading coefficients of \(A,B\)
units. Coprimality lifts over the nilpotent ideal \((\pi)\) by
lifting a Bézout relation and inverting its right hand side.
[Jet.Reduction.lift](Dec30QCJetFrame.lean)

We now use only the following conditions on \(A,B,G\in R[t]\).
They are pairwise coprime, the first two have unit leading coefficients,
\(A+B+G\) is divisible by \(h=\pi^{2b}\) with \(3h^3=0\), and
\[
                     (A+B+G)^3=n_0+24ABG                       \tag{3}
\]
for a constant \(n_0\). Here \(n_0=24c\).
By differentiation \(3(ABG)'=0\). In particular \(A\mid3A'\)
by coprimality. Multiplication by \(A\) preserves nonvanishing
and adds degrees because its leading coefficient is a unit. Thus
\(3A'=0\). Likewise \(3B'=0\), and cancellation gives \(3G'=0\).
[Jet.factors](Dec30QCJetFactor.lean)

Define \(P^\flat=\sum_i P_{3i}t^i\). When \(3P'=0\),
\(3P^\flat(t^3)=3P\). In particular the omitted terms are in
the kernel in the first fact. Each unit leading coefficient
survives with its degree divided by three.
[Jet.project and Jet.leading](Dec30QCJetProject.lean)

Replacing \(A,B,G\) by \(A^\flat(t^3),B^\flat(t^3),G^\flat(t^3)\)
preserves (3), and it preserves coprimality by lifting modulo the
same kernel. The conditions descend to the compressed polynomials
in \(t\). For coprimality one compresses the coefficients of a
Bézout relation by the same operation. The divisibility by \(h\)
is preserved directly. [Jet.cube_transfer](Dec30QCJetLift.lean) ·
[Jet.Row.contract_row](Dec30QCJetStep.lean)

Iteration forces both unit-leading degrees to be zero, contrary to
\(d>0\). The [descent theorem](Dec30QCJetDescent.lean) also forces
\(3G\) to be constant.

## Formal scope

[Jet.reduced_face](Dec30QCJetFrame.lean) combines (2), the lift and
the descent over a commutative ring of characteristic nine with the
specified annihilator and residue hypotheses. The named theorems
were checked using Lean 4.33.1 with only `propext`, `Classical.choice` and `Quot.sound`.
The valuation arguments, choice of the ring and application to
polynomial triples are on paper. The modules below depend only on
Mathlib and on earlier entries in this list. The common `Dec30QC`
prefix is omitted.

```
JetFactor JetProject JetLift JetStep JetDescent JetResidue JetFrame
```
