import CubicHarmonicAnchor
import CubicHarmonicExclusions
import SquarefreeRoughTail
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! A finite selection from the anchor set after deleting prime squares and
divisors in two ranges of an arbitrary set of forbidden primes. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicSelection
open Finset PrimeDenominatorForms SquarefreeCubicGrid SquarefreeCubicSieveBounds
  SquarefreeCubicSieve CubicHarmonicAnchor CubicHarmonicExclusions
open scoped Classical

def squares (a b c d : ℤ) (M A B Y K P : ℕ) := (Ico K P).biUnion fun k =>
  if (k+1).Prime then badAt a b c d M A B Y (k+1) else ∅

theorem square_mem {a b c d : ℤ} {M A B Y K P p : ℕ} (pp : p.Prime) (lo : K<p) (hi : p≤P)
    (z : ℕ×ℕ) (hz : z∈badAt a b c d M A B Y p) : z∈squares a b c d M A B Y K P := by
  have eqn : p-1+1=p := by have := pp.pos; omega
  exact mem_biUnion.mpr ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,by simpa [eqn,pp] using hz⟩

theorem low_squares {a b c d : ℤ} {M A B Y K W : ℕ} (kpos : 0<K)
    (classes : ∀ p : ℕ, p.Prime → K<p → ∃S:Finset (ZMod (p^2)), S.card≤3 ∧ Slopes a b c d p S)
    (divide : ∀ p : ℕ, p.Prime → p≤W → p^2∣Y) (unit : ∀p:ℕ, p.Prime → K<p → ¬p∣M) :
    (squares a b c d M A B Y K W).card ≤ 4*(Y^2/K) := by
  let event (k : ℕ) := if (k+1).Prime then badAt a b c d M A B Y (k+1) else ∅
  have each (k : ℕ) (hk : k∈Ico K W) : (event k).card≤4*(Y^2/(k+1)^2) := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    by_cases pp : (k+1).Prime
    · obtain ⟨S,hs,hr⟩ := classes _ pp (by omega)
      simpa [event,pp] using SquarefreeCubicSieveBounds.small (A:=A) (B:=B) pp
        (divide _ pp (by omega)) (unit _ pp (by omega)) hs hr
    · simp [event,pp]
  have all := sum_le_sum each
  rw [←mul_sum] at all
  exact (card_biUnion_le (s:=Ico K W) (t:=event)).trans
    (all.trans (Nat.mul_le_mul_left 4 (sum_inv_sq _ _ _ kpos)))

theorem high_squares {a b c d : ℤ} {M A B Y W P : ℕ} (wp : 0<W)
    (hA : A<M) (hB : B<M) (yp : 0<Y)
    (classes : ∀ p : ℕ, p.Prime → W<p → ∃S:Finset (ZMod (p^2)), S.card≤3 ∧ Slopes a b c d p S) :
    (squares a b c d M A B Y W P).card ≤ 3*P+4*(8*(M*Y)^2/W) := by
  let event (k : ℕ) := if (k+1).Prime then badAt a b c d M A B Y (k+1) else ∅
  have each (k : ℕ) (hk : k∈Ico W P) : (event k).card≤3+4*(8*(M*Y)^2/(k+1)^2) := by
    by_cases pp : (k+1).Prime
    · obtain ⟨S,hs,hr⟩ := classes _ pp (by have := (mem_Ico.mp hk).1; omega)
      simpa [event,pp] using SquarefreeCubicSieveBounds.large pp hA hB yp hs hr
    · simp [event,pp]
  have all := sum_le_sum each
  rw [sum_add_distrib,←mul_sum] at all
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ico] at all
  exact (card_biUnion_le (s:=Ico W P) (t:=event)).trans (all.trans (Nat.add_le_add
    (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 3 (Nat.sub_le ..))
    (Nat.mul_le_mul_left 4 (sum_inv_sq _ _ _ wp))))

theorem select_at_scale (E : ℕ→Prop) {a b c d : ℤ} (ha : a≠0)
    (irr : Irreducible (polynomial a b c d)) {M A B Y K W P t : ℕ}
    (hA : A<M) (hB : B<M) (yp : 0<Y) (kw : K≤W)
    (base : ∀p:ℕ, p.Prime → p≤K → ∀i j:ℕ, ¬(p:ℤ)∣val a b c d M A B Y (i,j))
    (height : 2*(M*Y)≤P)
    (sqheight : (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(2*(M*Y))^3≤P^2)
    (smallHeight : (a.natAbs+b.natAbs+c.natAbs+d.natAbs)*(2*(M*Y))^3 ≤ (M*Y)^2*t^8)
    (anHeight : t^9≤(M*Y)^2)
    (margin :
      (squares a b c d M A B Y K W).card+(squares a b c d M A B Y W P).card+
      ((primesIn E K W).biUnion (primitiveHit a b c d M A B Y)).card+
      ((primesIn E W ((M*Y)^2)).biUnion (primitiveHit a b c d M A B Y)).card <
      (anchored a b c d M A B Y t).card) :
    ∃ u v : ℕ, u.Coprime v ∧ form a b c d u v≠0 ∧ Squarefree (form a b c d u v).natAbs ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣form a b c d u v → K<p ∧ ¬E p := by
  let D₁ := squares a b c d M A B Y K W
  let D₂ := squares a b c d M A B Y W P
  let D₃ := (primesIn E K W).biUnion (primitiveHit a b c d M A B Y)
  let D₄ := (primesIn E W ((M*Y)^2)).biUnion (primitiveHit a b c d M A B Y)
  have cardBad : (D₁∪D₂∪D₃∪D₄).card ≤ D₁.card+D₂.card+D₃.card+D₄.card := by
    exact (card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _)
  have notSub : ¬anchored a b c d M A B Y t ⊆ D₁∪D₂∪D₃∪D₄ :=
    fun h => (Nat.not_lt_of_ge ((card_le_card h).trans cardBad)) margin
  obtain ⟨z,anc,clean⟩ := not_subset.mp notSub
  obtain ⟨q,hq,hit⟩ := mem_biUnion.mp anc
  obtain ⟨qp,_,qlo,qhi⟩ := mem_primes.mp hq
  obtain ⟨hg,qd⟩ := mem_filter.mp hit
  have avoid (p : ℕ) (pp : p.Prime) (kp : K<p) (pmax : p≤P) :
      z∉badAt a b c d M A B Y p := by
    intro hh
    apply clean
    by_cases pw : p≤W
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (square_mem pp kp pw z hh)))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (square_mem pp (by omega) pmax z hh)))
  obtain ⟨cp,nz,sq,small⟩ := good_at_pair yp hA hB ha irr height sqheight
    (fun p pp le i j => base p pp le i j) z hg avoid
  refine ⟨_,_,cp,nz,sq,?_⟩
  intro p pp pd
  have pk : K<p := by by_contra! h; exact small _ pp h pd
  refine ⟨pk,?_⟩
  intro exc
  have boundp : p≤(M*Y)^2 := by
    by_cases eqn : p=q
    · exact eqn ▸ qhi.trans anHeight
    have prod := ((Nat.coprime_primes pp qp).mpr eqn).mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp pd) (Int.natCast_dvd.mp qd)
    obtain ⟨vpos,vlim⟩ := point_bound ha irr hA hB yp z hg
    exact Nat.le_of_mul_le_mul_right ((Nat.le_of_dvd vpos prod).trans
      (vlim.trans (smallHeight.trans (Nat.mul_le_mul_left _ qlo.le)))) qp.pos
  apply clean
  have atp : z∈primitiveHit a b c d M A B Y p := mem_filter.mpr ⟨hg,cp,pd⟩
  by_cases pw : p≤W
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨p,mem_primesIn.mpr ⟨pk,pw,pp,exc⟩,atp⟩))
  · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_primesIn.mpr ⟨by omega,boundp,pp,exc⟩,atp⟩)

#print axioms select_at_scale
end ThreeCubesResearch.CubicHarmonicSelection
