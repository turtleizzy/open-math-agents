# Infinite supply of primes for the two sign corrections

Let \(L\) be positive and divisible by six. At a prime \(p>6\)
with \(p\equiv1\bmod L\), require
\[
                    r^2=6,\qquad 4+2r\in\mathbf F_p^{\times3}.
\]
For \(a=(u,v)\in\mathbf Z^2\) with \(m_a=u^2-6v^2\ne0\)
and \(p\nmid m_a\), write
\[
             \theta_a=\frac{u+vr}{u-vr}.
\]
The cube test on \(\theta_a\) and the initial test on \(4+2r\)
are unchanged under \(r\mapsto-r\). Indeed the conjugate products
are \(1\) and \(-8\), respectively.

**Recurrence theorem.** For a list \(T\) of such pairs and one
further pair \(a\), require all \(\theta_b\) for \(b\in T\) to be
cubes and \(\theta_a\) to be a noncube. If one prime meets all
conditions, including the nonvanishing requirements, then these
primes have a logarithmic coefficient
\[
                    w\ \ge\ \frac1{9\varphi(L)3^{|T|}} .
\]
Here the series over the selected primes, corrected by adding
\(w\log(s-1)\), has a finite limit as \(s\to1^+\). Its positive
coefficient implies infinitude. The same implication holds for
**two** specified noncubes, with an extra factor of three in the
denominator of the bound for a subset of the primes.

The Lean proofs are in namespace ThreeCubesResearch.Bridge.Supply.
The main results are [progress and Gate.infinite](Dec30CBSupplyRate.lean)
and [Match.repeat](Dec30CBSupplyGrid.lean). The printed dependencies
contain only propext, Classical.choice and Quot.sound.

## Example at squarefree levels

There is a set of primes \(p\equiv1\bmod72\) with logarithmic
coefficient at least \(1/648\) for which both sign corrections of
[the norm-six construction](Dec30CBTune.md) work. Take
\(T=\varnothing,\ a=(1,2),\ b=(5,3)\) with both ratios noncubes.
At \(p=937\) this holds with \(r=453,\ 4+2r=32^3\bmod p\).

For every such prime, \(n=10005p\) is positive and squarefree with
\(n\equiv-12\bmod27,\ n\equiv5\bmod8\). Apply the sign corrections
to \(m=-5p\), so \(n=-2001m\). We obtain a primitive integral row
\[
  A+B+C=n,\quad ABC=D^3,\quad D\ne0,\quad 2D+C=0
\]
with \(A,B,C\) cubes modulo every power of \(3n\). The [two conics](Dec30NXToric.md)
give a dense grid with these cube conditions, allowing exclusion
of any finite set of rational cube classes of \(A/C\).
The [modulo eight obstruction](Dec30CBNextLift.md) excludes
primitive exact lifts **on the initial conic**.
The Lean theorem is [squarefree_levels](Dec30CBSupplyGrid.lean).
The unrestricted global lift is still open in general.

## Proof of the recurrence theorem

Use the [number field](Dec30CBSupplyTower.lean)
\[
 K=\mathbf Q(\zeta_L,\sqrt6,\sqrt[3]{4+2\sqrt6}),\qquad
 d=[K:\mathbf Q]\le6\varphi(L).
\]
For a further pair \(a\) put
\[
 \beta_a=m_a(u-v\sqrt6)=(u+v\sqrt6)(u-v\sqrt6)^2.
\]
Reduction modulo \(p\) gives the same cube class as
\(\theta_a\). The identity \(\beta_a\bar\beta_a=m_a^3\)
makes this test independent of the square root chosen.

At any prime satisfying the initial conditions all the conjugates
of each displayed generator reduce to the prime field.
The [embedding count](Dec30CBSupplyMass.lean) separates distinct
images of all generators. Thus there are \(d\) distinct primes
of \(K\) above \(p\), of norm \(p\). For all sufficiently large
primes the converse follows by reducing a primitive root of
unity and the two radicals. The same argument for
\(K(\sqrt[3]{\beta_a})\) adds precisely the cube test on
\(\theta_a\). If even one good prime witnesses a noncube, a cube
root in \(K\) would be integral, giving a contradictory reduction.
So the second field has degree \(3d\) in that case.
The degree-one prime-ideal series limit, as grouped by
[CubeDetect](Dec30CubeDetectGroup.lean), gives the coefficient
\(1/d-1/(3d)=2/(3d)\) for the noncube test.

To add the list \(T\), let \(I_T(a)\) denote the indicator of all
the conditions, with \(a\) the noncube. Multiplication of the
pairs means multiplication in \(\mathbf Z[\sqrt6]\).
It multiplies the ratios, so away from finitely many primes
\[
 3I_{b::T}(a)=I_T(a)+I_T(ab)+I_T(ab^2)-2I_T(b).
\]
This is the [cubic residue identity](Dec30APIdentity.lean)
in the three classes. If the event on the left has a witness,
the same prime witnesses all three positive terms on the right.
Inductively each realized noncube event for \(T\) has a common
coefficient \(w_T\). The last event is either empty or has
coefficient \(w_T\). Thus for \(b::T\) the common coefficient is
\(w_T\) or \(w_T/3\). This proves the bound.

Finally, if \(\theta_a,\theta_b\) are both noncubes then one of
\(\theta_{ab},\theta_{ab^2}\) is a cube. Choose that pair as a
further forced cube and retain \(a\) as the noncube.
This event implies both required noncube tests and occurs at
the original witness.
