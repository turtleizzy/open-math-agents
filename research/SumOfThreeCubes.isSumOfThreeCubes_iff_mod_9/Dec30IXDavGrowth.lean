import Dec30IXDavenport

/-! Quantitative bounds for the Davenport construction at multiples of six. -/
namespace ThreeCubesResearch.IX.Davenport

set_option maxHeartbeats 1200000

def cost (m : ℤ) : ℤ := |12*m - 13| + |9*m^2 - 8|

theorem cost_pos (m : ℤ) : 0 < cost m := by
  unfold cost
  exact add_pos_of_pos_of_nonneg (abs_pos.mpr (by omega)) (abs_nonneg _)

variable {m b u x h j : ℤ}

theorem Data.size (r : Data m b u x h j)
    (hm : 3*|m| ≤ b) (hb : 14 + cost m ≤ b) :
    3*b^6 ≤ u ∧ u ≤ 5*b^6 ∧ b^27 ≤ h ∧ b ≤ |j| ∧
    |j| ≤ cost m * b^6 ∧ 4*|j| < h := by
  have hc := cost_pos m
  have hp : 1 ≤ b := by omega
  have hb2 : b ≤ b^6 := le_self_pow₀ hp (by decide)
  have h6 : 1 ≤ b^6 := by omega
  have e := r.sum
  have m1 := le_abs_self m
  have m2 := neg_le_abs m
  have lo : 3*b^6 ≤ u := by omega
  have up : 0 < u := by omega
  have h4 := pow_le_pow_left₀ (show 0 ≤ 3*b^6 by omega) lo 4
  rw [mul_pow] at h4
  have pq : 81*(b^6)^4 ≤ P u := by
    unfold P
    nlinarith [show 0 ≤ u^3 by positivity]
  have hh : b^27 ≤ h := by
    have e1 := mul_le_mul_of_nonneg_left pq (show 0 ≤ b^3 by positivity)
    rw [← r.diff] at e1
    rw [show b^3*(81*(b^6)^4) = 81*b^27 by ring] at e1
    have : 0 ≤ b^27 := by positivity
    omega
  have b2 : b^2 ≤ b^6 := pow_le_pow_right₀ hp (by decide)
  have large : b ≤ |j| := by
    have non : 1 ≤ |12*m - 13| := by
      have : 0 < |12*m - 13| := abs_pos.mpr (by omega)
      omega
    have f := mul_le_mul_of_nonneg_right non (show 0 ≤ b^6 by omega)
    rw [one_mul] at f
    have diff : (12*m - 13)*b^6 = 12*j - (9*m^2 - 8) := by
      linear_combination -r.shift
    have g := abs_add_le (12*j) (-(9*m^2 - 8))
    rw [← sub_eq_add_neg, abs_neg] at g
    rw [← diff, abs_mul, abs_of_nonneg (show 0 ≤ b^6 by omega), abs_mul] at g
    norm_num at g
    have f1 : 14*b ≤ b^2 := by nlinarith
    unfold cost at hb
    omega
  have small : |j| ≤ cost m * b^6 := by
    have e1 : 12*j = (12*m - 13)*b^6 + (9*m^2 - 8) := by
      linear_combination r.shift
    have g := abs_add_le ((12*m - 13)*b^6) (9*m^2 - 8)
    rw [← e1, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ b^6 by omega)] at g
    norm_num at g
    unfold cost
    rw [add_mul]
    have a := mul_le_mul_of_nonneg_left h6 (abs_nonneg (9*m^2 - 8))
    rw [mul_one] at a
    omega
  refine ⟨lo,by omega,hh,large,small,?_⟩
  have q : cost m * b^6 ≤ b^7 := by
    rw [show b^7 = b*b^6 by ring]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have b7 : 0 < b^7 := by positivity
  have b8 : 4*b^7 < b^8 := by
    rw [show b^8 = b*b^7 by ring]
    exact mul_lt_mul_of_pos_right (by omega) b7
  have b27 : b^8 ≤ b^27 := pow_le_pow_right₀ hp (by decide)
  omega

theorem Data.estimates (r : Data m b u x h j)
    (hm : 3*|m| ≤ b) (hb : 14 + cost m ≤ b) :
    0 < u ∧ b ≤ h ∧ b ≤ |j| ∧ 4*|j| < h ∧
    |j|^9 ≤ (cost m)^9 * h^2 ∧ |3*u*j|^9 ≤ (15*cost m)^9 * h^4 := by
  obtain ⟨lo,hi,hh,hj,small,gap⟩ := r.size hm hb
  have hc := cost_pos m
  have hp : 1 ≤ b := by omega
  have bp : 1 ≤ b^6 := one_le_pow₀ hp
  have h1 : b ≤ b^27 := le_self_pow₀ hp (by decide)
  refine ⟨by omega,by omega,hj,gap,?_,?_⟩
  · have w := pow_le_pow_left₀ (abs_nonneg _) small 9
    rw [mul_pow, show (b^6)^9 = (b^27)^2 by ring] at w
    exact w.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hh 2) (by positivity))
  · have w : |3*u*j| ≤ (15*cost m)*b^12 := by
      rw [abs_mul, abs_of_pos (show 0 < 3*u by omega)]
      have z := mul_le_mul (show 3*u ≤ 15*b^6 by omega) small
        (abs_nonneg j) (show 0 ≤ 15*b^6 by omega)
      exact z.trans_eq (by ring)
    have k := pow_le_pow_left₀ (abs_nonneg _) w 9
    rw [mul_pow, show (b^12)^9 = (b^27)^4 by ring] at k
    exact k.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hh 4) (by positivity))

#print axioms cost_pos
#print axioms Data.size
#print axioms Data.estimates

end ThreeCubesResearch.IX.Davenport
