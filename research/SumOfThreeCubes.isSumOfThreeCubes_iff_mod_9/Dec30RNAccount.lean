import Dec30RNRepeat

/-! Summing the expected cost over all moduli in one range. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {Ω : Type} [Fintype Ω] {j N M : ℕ}

variable [Nonempty Ω] {S : Finset ℕ} {b : ℕ → Ω → ℕ}

def charge_at (b : ℕ → Ω → ℕ) (f : Fin M → Ω) (j q : ℕ) :=
  (2:ℝ)^(∑ i ∈ range j, b q (extend f i)) / 16^j

def tests (S : Finset ℕ) (j : ℕ) := S.filter (· ≤ 2^j)

theorem test_size (s : ∀ q ∈ S, 0 < q) (j : ℕ) : (tests S j).card ≤ 2^j := by
  have i : tests S j ⊆ Icc 1 (2^j) := fun q e =>
    mem_Icc.mpr ⟨s q (mem_filter.mp e).1,(mem_filter.mp e).2⟩
  simpa using card_le_card i

theorem account (s : ∀ q ∈ S, 0 < q) (h : ∀ q ∈ S, ∑ x, (2:ℝ)^(b q x) ≤
    3*Fintype.card Ω) (r : j ≤ M) :
    (∑ f : Fin M → Ω, ∑ q ∈ tests S j, charge_at b f j q) ≤
      (3/8:ℝ)^j * Fintype.card (Fin M → Ω) := by
  let R : ℝ := Fintype.card (Fin M → Ω)
  have z : 0 ≤ R := Nat.cast_nonneg _
  rw [sum_comm]
  calc
    _ ≤ ∑ _q ∈ tests S j, 3^j * R / 16^j := by
      refine sum_le_sum fun q e => ?_
      unfold charge_at
      rw [←sum_div]
      exact div_le_div_of_nonneg_right (repeats M (h q (mem_filter.mp e).1) r) (by positivity)
    _ ≤ (2:ℝ)^j*(3^j * R / 16^j) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast test_size s j) (by positivity)
    _ = _ := by
      rw [show (3/8:ℝ) = 2*3/16 by norm_num,div_pow,mul_pow]
      unfold R
      ring

#print axioms account

end
end ThreeCubesResearch.RN
