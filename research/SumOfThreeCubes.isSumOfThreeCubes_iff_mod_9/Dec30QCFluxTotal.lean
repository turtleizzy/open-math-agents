import Dec30QCFluxPlane

/-! Every nonzero total places at least one pair sum within a controlled range. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

variable {A B D : ℚ}

theorem pair_small (hH : 24 ≤ H) (ht : 1 ≤ |t|)
    (he : x+y+z=t) (hn : x^3+y^3+z^3=n) (hnb : |n| ≤ H) :
    |y+z| ≤ H*|t| ∨ |z+x| ≤ H*|t| ∨ |x+y| ≤ H*|t| := by
  by_contra! h
  have hp : 0 < H*|t| := mul_pos (by linarith) (by linarith)
  have hg : 3*(H*|t|)^3 ≤ |t^3-n| := by
    rw [show t^3-n=3*(y+z)*(z+x)*(x+y) by rw [← he,← hn]; ring,
      abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℚ)<3)]
    rw [show 3*(H*|t|)^3=3*(H*|t|)*(H*|t|)*(H*|t|) by ring]
    gcongr 3*?_ * ?_ * ?_
    · exact h.1.le
    · exact h.2.1.le
    · exact h.2.2.le
  rw [mul_pow] at hg
  have h₁ := abs_sub (t^3) n
  rw [abs_pow] at h₁
  have h₂ := one_le_pow₀ (n:=3) ht
  have h₃ := le_self_pow₀ (n:=3) (show 1 ≤ H by linarith) (by decide)
  have h₄ := mul_lt_mul_of_pos_right (show H+1 < 3*H^3 by linarith)
    (zero_lt_one.trans_le h₂)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ H by linarith)
  linarith

theorem far (hH : 24 ≤ H) (ha : |A| ≤ H) (hk : H^20000000001 < |K|) :
    H^20000000000 < |K-A| := by
  have ho : 1 ≤ H := by linarith
  have e : H^20000000000+H ≤ H^20000000001 := by
    conv_rhs => rw [show 20000000001=20000000000+1 by decide,pow_succ]
    have h₁ := le_self_pow₀ ho (show 20000000000≠0 by decide)
    have h₂ := mul_le_mul_of_nonneg_left (show 2 ≤ H by linarith)
      (zero_le_one.trans (ho.trans h₁))
    linarith
  have h := (abs_add_le (K-A) A)
  rw [sub_add_cancel] at h
  linarith

theorem near (hH : 24 ≤ H) (hc : |c| ≤ H) (hs : |y+z| ≤ H*|t|)
    (hk : H^20000000000 < |k|) : |c*(y+z)| * H^400 ≤ |k*t| := by
  have ho : 1 ≤ H := by linarith
  have hp := zero_lt_one.trans_le ho
  rw [abs_mul,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hc hs (abs_nonneg _) hp.le) (pow_nonneg hp.le _))
  rw [← mul_assoc H H,mul_right_comm,mul_comm (_*_) (H^400),← sq,← pow_add]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ ho (by decide : 400+2≤20000000000)).trans hk.le) (abs_nonneg _)

#print axioms pair_small
#print axioms far
#print axioms near


end
end Flux

end ThreeCubesResearch.QC
