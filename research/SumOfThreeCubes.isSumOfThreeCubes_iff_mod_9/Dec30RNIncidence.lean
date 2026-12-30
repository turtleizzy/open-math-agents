import Dec30RNCollect

/-! A uniform estimate for a linear congruence after conditioning on the prime-field choices. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

theorem count (hd : 0 < d) (dl : d ∣ L) (t : prim d v) (w : K.Plan) :
    ((hit w L d v).card:ℝ)*d ≤ (A.B:ℝ)^4 * Fintype.card (K.Sample L) * charge K d v := by
  have h : (d:ℝ) ≤ (A.B:ℝ)^4 * K.Gd d * K.S d := by
    have d0 : d ≤ A.B^4 * K.Gd d * K.S d := calc
      _ = d.gcd K.M * K.S d := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ ≤ _ := Nat.mul_le_mul_right _ K.active
    exact_mod_cast d0
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans
  rw [mul_assoc ((A.B:ℝ)^4) (Fintype.card _) (charge K d v),←marks_all K L t]
  calc
    _ = ((A.B:ℝ)^4 * K.Gd d) * (((hit w L d v).card:ℝ)*K.S d) := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (less_marks hd dl t w) (Nat.cast_nonneg _)) (by positivity)

def eligible (d : ℕ) (v : Trip ℤ) (w : K.Plan) (L : ℕ) :=
  if prim d v then hit w L d v else ∅

theorem card_bound (hd : 0 < d) (dl : d ∣ L) (w : K.Plan) (v : Trip ℤ) :
    ((eligible d v w L).card:ℝ)*d ≤
      (A.B:ℝ)^4 * Fintype.card (K.Sample L) * charge K d v := by
  unfold eligible
  split
  · next b => exact count hd dl b w
  rw [card_empty,Nat.cast_zero,zero_mul]
  exact mul_nonneg (by positivity) (charge_pos K d v)

#print axioms count
#print axioms card_bound

end
end ThreeCubesResearch.RN
