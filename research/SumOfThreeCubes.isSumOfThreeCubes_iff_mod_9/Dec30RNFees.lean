import Dec30RNFee

/-! The extra cost for all common factors is summable. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}

variable {w : K.Plan} {v : Trip ℤ}

variable {X Y : ℕ}

def limit := cost * (∑' n : ℕ, (1:ℝ)/(n:ℝ)^2) + 1

theorem limit_pos : 0 < limit := by
  have h : 0 ≤ ∑' n : ℕ, (1:ℝ)/(n:ℝ)^2 := tsum_nonneg fun _ => by positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg cost_pos.le h) (by norm_num)

theorem fees (hq : 0 < q) {s : Finset ℕ} (sub : s ⊆ q.divisors) :
    ∑ g ∈ s, fee q g / (g:ℝ)^2 ≤ limit := by
  have h (g) (e : g ∈ s) : fee q g / (g:ℝ)^2 =
      cost * (1 / (g:ℝ)^2) + 1 / stretch q := by
    have a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (sub e)).1 hq
    have b := stretch_pos hq
    unfold fee
    field_simp
  rw [sum_congr rfl h,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).sum_le_tsum s
        (fun _ _ => by positivity)) cost_pos.le
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast stretch_pos hq : (0:ℝ)< stretch q),
    one_mul]
  exact Nat.cast_le.mpr ((card_le_card sub).trans (stretch_big hq).1)

theorem volume (gp : 0 < g) (gx : g ≤ X) :
    (↑(2*(X/g)+1):ℝ)^3*g ≤ (3*(X:ℝ))^3 / (g:ℝ)^2 := by
  rw [le_div_iff₀ (by positivity),mul_assoc,←pow_succ',←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h : (2*(X/g)+1)*g ≤ 3*X := by
    rw [add_mul,mul_assoc,one_mul]
    have hh := Nat.div_mul_le_self X g
    omega
  exact_mod_cast h

#print axioms fees
#print axioms volume

end
end ThreeCubesResearch.RN
