import Dec30QCFluxNumeric

/-! Bounding the scale, radius and connection by a single fixed power. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

theorem cap_abs (hx : Cap H (C x) i) : |x| ≤ H^i := by
  rwa [Cap,mass_C] at hx

theorem kappa_small (hn : 24 ≤ H) (hl : |l| ≤ H) (hm : |m| ≤ H) :
    |kappa l m| ≤ H^200 := by
  rw [kappa,abs_div,abs_of_pos (show (0:ℚ)<12 by norm_num)]
  apply le_trans (div_le_self (abs_nonneg _) (by norm_num : (1:ℚ)≤12))
  apply cap_abs
  simp only [map_sub,map_add,map_mul,map_ofNat,map_one,map_pow]
  have h₁ := (Cap.num hn 3 (by decide)).mul ((Cap.C hm).pow 2)
  have h₂ := (Cap.num hn 4 (by decide)).mul ((Cap.C hl).pow 3)
  exact (Cap.sub hn (Cap.add hn h₁ (Cap.one _)) h₂).mono (by linarith) (by decide)

theorem limit (f : Scale l m a) (hn : 24 ≤ H)
    (hl : |l| ≤ H) (hm : |m| ≤ H) (ha : |a| ≤ H^56) :
    Limit l m a (H^200) := by
  have ho : 1 ≤ H := by linarith
  have hh := le_self_pow₀ ho (show 200≠0 by decide)
  have hc : Cap H (C a) 56 := by rwa [Cap,mass_C]
  refine ⟨⟨f,hn.trans hh,ha.trans (pow_le_pow_right₀ ho (by decide)),?_,?_,?_,
    kappa_small hn hl hm⟩,cap_D hn hl hm,cap_U hn hl hm,cap_V hn hl hm,
    cap_W hn hl hm,cap_B hn hl hm⟩
  · rw [abs_div,abs_of_pos (show (0:ℚ)<3 by norm_num)]
    apply le_trans (div_le_self (abs_nonneg _) (by norm_num : (1:ℚ)≤3))
    apply cap_abs
    rw [map_neg,map_pow]
    exact (hc.pow 3).neg.mono ho (by decide)
  · apply cap_abs
    rw [map_mul,map_pow]
    exact ((Cap.C hl).mul (hc.pow 2)).mono ho (by decide)
  have h₁ := Cap.sum hn (Cap.C hm) (((Cap.C hl).pow 2).mul hc)
  rw [← map_pow,← map_mul,mass_C,mass_C] at h₁
  exact h₁.trans (pow_le_pow_right₀ ho (by decide))

structure Inputs (l m r H : ℚ) : Prop where
  big : 24 ≤ H
  clear : r ∈ ZQ
  rne : r ≠ 0
  bound : |r| ≤ H
  rl : r*l ∈ ZQ
  rm : r*m ∈ ZQ
  rl_bound : |r*l| ≤ H
  rm_bound : |r*m| ≤ H

def aux (l r : ℚ) := r^3-4*(r*l)^3
def denom (l r : ℚ) := 192*r*aux l r

theorem Inputs.size (s : Inputs l m r H) : |denom l r| ≤ H^7 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) s.bound 3
  have h' := pow_le_pow_left₀ (abs_nonneg _) s.rl_bound 3
  have ha : |aux l r| ≤ 5*H^3 := by
    apply le_trans (abs_sub _ _)
    rw [abs_pow,abs_mul,abs_pow,abs_of_pos (show (0:ℚ)<4 by norm_num)]
    linarith
  have hi := s.big
  have hn : 0 < H := by linarith
  rw [denom,abs_mul,abs_mul,abs_of_pos (show (0:ℚ)<192 by norm_num)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left s.bound (by norm_num : (0:ℚ)≤192))
    ha (abs_nonneg _) (by positivity))
  have h₃ := pow_le_pow_left₀ (by norm_num : (0:ℚ)≤24) hi 3
  have h₄ := mul_le_mul_of_nonneg_right h₃ (pow_nonneg hn.le 4)
  linarith only [h₄,pow_nonneg hn.le 4]

#print axioms kappa_small
#print axioms limit
#print axioms Inputs.size


end
end Flux

end ThreeCubesResearch.QC
