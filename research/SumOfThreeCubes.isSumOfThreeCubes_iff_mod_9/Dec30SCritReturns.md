# Return groups for the finite-product argument

Use the setup, notation and entropy results of
[Orbits](Dec30SCritOrbits.md). This is a paper continuation of
[BAEntropy](Dec30BAEntropy.md), using its compact-orbit proof of
multiple recurrence. We detail the extensions used below.

Let \(p,r\in S\) be distinct. Assume joint ergodicity for the
commuting generators, and use any one of the following settings.

1. One linear coordinate with \(h(T_p)>0\). At \(r\) we may use
   the usual generator or its inverse, also in a fixed changed
   local basis. Call the chosen generator \(B\).
2. One affine coordinate with \(h(T_p)>0\). At \(r\) use the usual
   generator, or use the last modified generator of
   [Orbits](Dec30SCritOrbits.md#a-rate-identity-and-a-lower-bound),
   calling it \(B\). The other generators are unchanged.
3. A product with the usual actions and
   \(h(T_p\mid\mathcal L)>0\), where \(\mathcal L\) is the factor
   of all the linear blocks. Use \(B=T_r\).

At \(r\) write \(W\) for the full expanding group of \(B\)
and use the filtration \(W_j\) of Orbits. The conclusions are
as follows.

* In the linear case the probability is invariant under a fixed
  nonzero \(\mathbb Q_r\)-subspace of \(W\).
* In the product case, for almost every point \(x\) there is a
  nonzero Lie subspace of the pure translations at \(r\) whose
  entire exponential orbit at \(x\) lies in the support. In this
  subspace one can choose a fixed nonzero translation direction,
  simultaneously for almost all \(x\), which at each coordinate
  is zero or a row eigenvector of the local diagonal.
* In the single affine case suppose furthermore that there is a
  conull Borel set meeting each orbit of the pure translations
  at \(r\) in at most one point. Then for the modified action the
  probability is invariant under some fixed nonzero subspace of
  the expanding **linear** group at \(r\).
  For the usual action there is a measurable field \(L_x\) of
  nonzero Lie subspaces of the \((\beta,\gamma)\)-space, with
  injective projection to \(\beta\). Upon conditioning on this
  field, almost every conditional measure is invariant under
  the corresponding \(\exp L_x\). If the original probability
  is invariant also under \(V_r\), this invariance passes to
  the same conditional measures.

The conull-set hypothesis in the third conclusion holds for
any affine probability of zero entropy relative to its linear
projection for the usual \(T_r\). Indeed by (2) of Orbits the
entropy of the \(N\)-step compact \(U_r\)-orbit label given
the \(U_{r,0}\)-orbit and the linear point is zero for every
\(N\). These labels distinguish individual points in a compact
orbit. The intersection of this orbit with a given linear fiber
is precisely the orbit of the integral pure translations,
by freeness on the linear projection. Thus the conditional
measure over this orbit is a point mass. Taking the Borel set
on which each point equals its assigned point mass gives the
conclusion for integral translations. Repeat for all larger
compact groups using the countably many \(T_r\) iterates, and
intersect. In particular the conull-set property persists in
almost every component of **any** disintegration.

## Positive conditional entropy at the other place

Let \(\mathcal D\) be trivial in the first two settings, and
\(\mathcal L\) in the third. At \(p\) take \(E=U_p\) in the
first two settings and take its pure translations in the third.
The orbit sigma algebra \(\mathcal H_j^E\) equals
\(\mathcal H_j^{U_p}\vee\mathcal D\), by the same freeness
argument. The one-step label for \(E\) thus has positive
conditional entropy \(a\) given the \(E_0\)-orbit, by the rate
identity. Its pointwise information at \(x\) is invariant under
all generators other than \(T_p\). These act isometrically on the
local group and preserve both \(E_0,E_{-1}\). By the product
rule for conditional probabilities and Birkhoff, as in
[BAEntropy, (3)](Dec30BAEntropy.md#conditional-probabilities-on-compact-orbits),
the conditional probability of \(xE_0\) given \(xE_N\) is
\(\exp(-aN+o(N))\) almost surely.

For the conditional law on \(xW_j\) put \(\lambda_{j,x}\)
equal to its pullback by \(w\mapsto xw\), and write
\(\psi(x)=(\lambda_{j,x})_{j\in\mathbb Z}\).
It is equivariant under all generators. In particular
\(T_p\) acts on the target by isometries. Negative \(T_p\)-times
contract \(E\), so the Lusin comparison of
[BAEntropy, (4)](Dec30BAEntropy.md#a-factor-constant-on-the-other-expanding-orbits)
shows that \(\mathcal C=\sigma(\psi)\vee\mathcal D\) is contained
in every \(\mathcal H_N^E\) modulo null sets.

It follows that \(h(B\mid\mathcal C)>0\). Indeed if this rate
were zero, use
[the compact return argument](Dec30BAEntropy.md#many-returns-would-be-necessary-if-the-conditional-rate-vanished)
with \(E\) in place of \(U_p\). To recall the details, take
\(m=\lfloor\kappa N\rfloor\) with \(\kappa\log r>40\log p\),
and a small bounded identity neighborhood \(O\), integral
at finite places. There is a partition of finite entropy whose
name on \([-m,m]\) for \(B\) at points in a given positive
measure compact set lies inside
\(x\bigcap_{|j|\le m}\alpha_B^j O\). The partition by first
return gaps in the cited proof applies since the maps on local
matrices have bounded logarithmic distortion per step.
The conditional entropy of this name given the \(E_N\)-orbit
is \(o(N)\), since the same holds over \(\mathcal C\).
Adjoin one bit indicating whether the \(E_0\)-orbit at that
point has conditional mass \(\le e^{-aN/2}\) in \(E_N\).
This costs at most \(\log 2\). The resulting atom has conditional
mass \(\ge e^{-aN/4}\) with probability tending to one, by the
information bound, and the bit is set with probability tending
to one. Consequently at one typical compact point for infinitely
many \(N\) there are at least \(e^{aN/4}\) returns
\[
        x u_i=x z_i,\qquad
        u_i\in E_N,\quad z_i\in\bigcap_{|j|\le m}\alpha_B^j O
\]
in distinct \(E_0\)-cosets.

For a representative \(h\) of \(x\), the distinct rational
return matrices \(h u_i z_i^{-1}h^{-1}\) contradict
[the polynomial matrix count](Dec30BAEntropy.md#the-matrix-count-contradicts-5).
We specify its application. In each coordinate the linear blocks
are bounded outside \(p\) and \(O_h(p^{6N})\) at \(p\).
At \(r\) their conjugates in the fixed local basis are block
diagonal to precision \(O(r^{-3m})\) for a singleton and a pair.
For the modified action the singleton is in the third position
with weight \(2\) and the other two have weight \(-1\). Reorder
the basis, use both signs of time as in the cited count and
reverse signs when necessary. The tempered lower bound on
products of norms of all rational \(R\)-rows and columns uses
only return to compacts with positive frequency for this linear
action, which holds for \(B\) itself. The off-block commutator
and eigenvector arguments therefore apply identically. The
translation entries in the conjugated matrices are
\(O(r^{-3m})\) or smaller, since the modified displacement
weights have exponents \(6,9,9\). Thus the product formula
allows at most one translation for each linear block.
In the product setting even the linear blocks at \(p\) are
bounded independently of \(N\), as \(E\) consists of pure
translations. There are then only boundedly many choices.
This proves the claimed positive relative entropy.

## Local Lie subspaces

The rate identity for \(B\) gives two typical points \(x,xw\)
on a common \(W_0\)-orbit with the same \(\mathcal C\)-value and
different \(W_{-1}\)-labels, on a positive-measure set of starting
points \(x\). This follows by disintegration and the positive
conditional label entropy. In setting 3 the displacement \(w\)
must be a pure translation because the linear points agree.

Define \(I_x\subset W\) by
\[
 w\in I_x\quad\Longleftrightarrow\quad
        (L_w)_*\lambda_{j,x}=\lambda_{j,x}
                               \quad\text{whenever } w\in W_j .
\]
The equal-\(\psi\) points above produce nonidentity elements in
\(I_x\), by change of base point and compatibility on nested
compact groups. The subgroups are closed and equivariant.
In setting 3 their intersection with the translation group
is nontrivial almost surely, using ergodicity. In all settings
\[
      I_x=\exp L_x,\qquad
      L_x=\operatorname{span}_{\mathbb Q_r} \log I_x,\qquad
             x I_x\subset\operatorname{supp}\mu                   \tag{5}
\]
almost surely. The proof of
[BAEntropy, (8)–(9)](Dec30BAEntropy.md#a-subgroup-inside-the-support)
applies directly. For clarity the groups have nilpotency class
at most two. Integer powers extend to \(\mathbb Z_r\)-powers
by closure, and central commutators remove the quadratic terms
in products of the exponentials of a Lie basis with coefficients
in \(2\mathbb Z_r\). This gives a neighborhood of zero in the
span. Apply recurrence for \(B^{-1}\) to the events with a fixed
such neighborhood, since the inverse contracts the entire Lie
space. This gives the whole exponential. The measurability
arguments by compact projection in the cited proof apply also
to intersections with any fixed closed linear subspace.

The equivariant subspace \(L_x\) splits into its pieces of each
different \(B\)-weight. In Plücker coordinates each component
scales by a power of \(r\). Recurrence to the original subspace
along a subsequence forces all its nonzero Plücker coordinates
to have the same weight, so \(L_x\) is invariant under the
diagonal and splits by its distinct eigenvalues. Consequently
\(L_{Bx}=L_x\) almost surely. In the linear case all actions are
scalar on \(W\), giving a fixed nonzero subspace by ergodicity.
The conditional laws on the abelian groups are invariant by its
local translations and give actual invariance of the probability.

In the product case the pure translation part of \(L_x\) likewise
splits into its two weights, the first entries and the other two
entries of all affine coordinates. All other generators act by
scalars on each such part. Hence both parts are fixed almost
surely by ergodicity. Take a nonzero vector in either nonzero
part. This proves the second conclusion, including the support
assertion by (5).

## Lifting an affine subgroup without pure translations

Now take the single affine case with the conull-set hypothesis.
The subgroup \(I_x\) contains no nontrivial pure translation
almost surely. Otherwise its left action on a based compact
conditional law would preserve the measure, but map almost
every point into the same translation orbit at a different
point. Indeed a displacement \(u\mapsto w u\) with \(w\) a
pure translation gives right displacement \(u^{-1}w u\)
also a pure translation. The conditional law is supported up
to null sets on the given conull Borel set, a contradiction.

For the modified action the weight splitting therefore leaves
only the pure linear entries with weight \(3\). This subspace
is fixed by ergodicity, since all remaining generators act
trivially on its linear entries. For the usual action only the
weight \(3\) space \((\beta,\gamma)\) can occur, and its
projection to the column \(\beta\) is injective. We explain
the passage from left invariance of conditional laws to right
invariance in these assertions.

The field \(L_x\), being \(B\)-invariant, is constant on the
typical points of each expanding compact orbit, by Lusin's
theorem and common compact visits at contracting times.
For the usual action the same holds along the opposite group
\(V_r\) if the measure is invariant under it, using the other
time direction. For a typical \(x\) and almost every
\(u\in W_j\) for \(\lambda_{j,x}\), we thus have
\(I_{xu}=I_x\), and also
\(\lambda_{j,xu}=(L_{u^{-1}})_*\lambda_{j,x}\).
In particular for \(w\in I_x\cap W_j\), the law
\(\lambda_{j,x}\) is invariant under both left translations by
\(w\) and by \(u w u^{-1}\). Their quotient is a pure central
translation, hence identity by the conull-set property.
As a result the left action by \(w\) agrees almost surely with
the right action. This proves the asserted right invariance.
For the usual action disintegrate first according to \(L_x\).
Because this field is constant almost surely on each compact
orbit in question, the same conditional laws on those orbits
work in almost every resulting component. The assertions may
first be imposed on countable dense subsets of each subgroup,
using measurable bases of the field, then extended by continuity.
This finishes the return group statements.
