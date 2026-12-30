import Dec30RNScale

/-! Combining the short-period estimate and the crude estimate for large common factors. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

variable {X Y : ℕ}

def cost : ℝ := 25^24*9
def fee (q g : ℕ) : ℝ := cost + (g:ℝ)^2/stretch q

theorem cost_pos : 0 < cost := by unfold cost; positivity
theorem fee_pos (q g : ℕ) : 0 < fee q g :=
  add_pos_of_pos_of_nonneg cost_pos (by positivity)

theorem mean_bound (K : Pack A) (hd : 0 < d) (dq : d ∣ q) (hq : 0 < q)
    (e : scale q X) (gp : 0 < g) (x : ℤ) (hy : Y=2*(X/g)+1) :
    ∑ v ∈ region x Y, charge K d v ≤ fee q g * (Y:ℝ)^3 := by
  by_cases s : g^2 ≤ X
  · obtain ⟨y,u,t⟩ := control hq e s gp dq hy
    apply (eval_charge K hd x y u t).trans
    change (25:ℝ)^24 * (9 * (Y:ℝ)^3) ≤ _
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ (g:ℝ)^2 / stretch q)) (by positivity)
  have z : 0 < stretch q := stretch_pos hq
  have h : (stretch q)^2 ≤ g^2 :=
    (Nat.pow_le_pow_right z (by decide : 2 ≤ 8)).trans (e.1.trans (le_of_lt (lt_of_not_ge s)))
  have j : (stretch q:ℝ) ≤ (g:ℝ)^2/stretch q := by
    rw [le_div_iff₀ (by positivity),←sq]; exact_mod_cast h
  have a : (25:ℝ)^(K.rest d).card ≤ (stretch q:ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_left (by decide : (25:ℕ) ≤ 48) _).trans
      ((Nat.pow_le_pow_right (by decide : (0:ℕ)<48) ((K.restrict hd).trans
        (card_le_card (Nat.primeFactors_mono dq hq.ne')))).trans (stretch_big hq).2)
  apply (sum_le_sum fun v (_ : v ∈ region x Y) =>
    (crude coeff_law (K.rest d) v).trans (a.trans (j.trans
       (le_add_of_nonneg_left cost_pos.le)))).trans
  rw [sum_const,region_card,nsmul_eq_mul,Nat.cast_pow,mul_comm]
  exact le_rfl

#print axioms mean_bound

end
end ThreeCubesResearch.RN
