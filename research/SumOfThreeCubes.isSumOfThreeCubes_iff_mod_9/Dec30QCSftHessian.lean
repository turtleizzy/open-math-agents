import Dec30QCSftBase

/-! The Hessian leaves one exceptional residue away from primes dividing k. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

open BinaryCubicValues

theorem small_ne (hp : 11 ≤ p) {i : ℕ} (hi : 0 < i) (h : i < 11) :
    (i:ZMod p) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt hi (by omega)
      ((CharP.cast_eq_zero_iff (ZMod p) p i).mp e)

theorem hessian [Fact p.Prime] (hp : 11 ≤ p) {k : ZMod p} (hk : k ≠ 0) :
    let B := 3*(k^2-2*k-1)
    let C := 3*(3*k+1)
    B^2 ≠ 3*1*C ∨ B*C ≠ 9*1*(-1) ∨ C^2 ≠ 3*B*(-1) := by
  dsimp only
  by_contra! h
  have n₂ : (2:ZMod p) ≠ 0 := by exact_mod_cast small_ne hp (i:=2) (by decide) (by decide)
  have n₃ : (3:ZMod p) ≠ 0 := by exact_mod_cast small_ne hp (i:=3) (by decide) (by decide)
  have n₇ : (7:ZMod p) ≠ 0 := by exact_mod_cast small_ne hp (i:=7) (by decide) (by decide)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero n₂ (pow_ne_zero 4 n₃)) n₇) hk
  linear_combination -50*h.2.1+(15*k-31)*h.2.2

theorem ordinary [Fact p.Prime] (hp : 11 ≤ p) {k n : ZMod p} (hk : k ≠ 0) (hn : n ≠ 0) :
    ∃ t s, G k t s=n := by
  obtain ⟨t,s,e⟩ := of_hessian hp (hessian hp hk) hn
  refine ⟨t,s,?_⟩
  unfold BinaryCubicValues.form at e
  unfold G
  linear_combination e

set_option maxRecDepth 6000 in
set_option maxHeartbeats 700000 in
theorem at_seven : ∀ k n : ZMod 7, k ≠ 0 → k ≠ 1 → ∃ t s, G k t s=n := by
  decide

#print axioms hessian
#print axioms ordinary
#print axioms at_seven

end Sft

end ThreeCubesResearch.QC
