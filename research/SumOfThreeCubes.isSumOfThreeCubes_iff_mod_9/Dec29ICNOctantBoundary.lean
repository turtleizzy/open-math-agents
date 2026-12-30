import Dec29ICNOctantData

/-! The common one-chain has a single odd vertex. -/
namespace ThreeCubesResearch.ICN.Octant.Data

open Finset
variable {I V E T : Type} [DecidableEq V] [DecidableEq T]
  {D : Data I V E T}

omit [DecidableEq V] in
theorem local_row (D : Data I V E T) {e : E} {v : V} (he : e ∈ D.stars v) :
    D.up e v * D.boundary (D.h (D.pv v)) e =
    ∑ t ∈ (D.stars v).biUnion D.tops,
      (if t ∈ D.tops e then D.up e v * D.down t e else 0) * D.h (D.pv v) t := by
  unfold boundary
  rw [mul_sum]
  trans ∑ t ∈ D.tops e,
    (if t ∈ D.tops e then D.up e v * D.down t e else 0) * D.h (D.pv v) t
  · apply sum_congr rfl
    intro t ht
    rw [if_pos ht,mul_assoc]
  · apply sum_subset
    · exact fun t ht => mem_biUnion.mpr ⟨e,he,ht⟩
    · intro t _ ht
      rw [if_neg ht,zero_mul]

theorem vanish_two (R : D.Rules) (v : V) :
    ∑ e ∈ D.stars v, D.up e v * D.boundary (D.h (D.pv v)) e = 0 := by
  rw [sum_congr rfl (fun e he => local_row D (e:=e) (v:=v) he),sum_comm]
  apply sum_eq_zero
  intro t _
  rw [←sum_mul]
  by_cases ne : D.h (D.pv v) t = 0
  · exact mul_eq_zero_of_right _ ne
  · exact mul_eq_zero_of_left (R.triangle v t ne) _

theorem odd (R : D.Rules) (v : V) :
    ∑ e ∈ D.stars v, D.up e v * D.C e = if v = D.root then 1 else 0 := by
  trans ∑ e ∈ D.stars v, D.up e v * D.corrected (D.pv v) e
  · apply sum_congr rfl
    intro e _
    by_cases ne : D.up e v = 0
    · rw [ne,zero_mul,zero_mul]
    · rw [select R ne]
  · simp only [corrected,mul_add,sum_add_distrib,vanish_two R,add_zero]
    exact R.axis v

#print axioms vanish_two
#print axioms odd

end ThreeCubesResearch.ICN.Octant.Data
