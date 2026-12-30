import Dec30QCFluxTotal

/-! Bounding the quotient when the chosen pair sum is small. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

variable {A B D : ℚ}

theorem coefficient_sizes (ha : 4*|A| ≤ H) (hb : 4*|B| ≤ H) (hd : 4*|D| ≤ H) :
    |A| ≤ H ∧ |B-D| ≤ H ∧ |B-A| ≤ H ∧ |2*A-B-D| ≤ H := by
  have h₁ := abs_sub B D
  have h₂ := abs_sub B A
  have h₃ := abs_sub (2*A-B) D
  have h₄ := abs_sub (2*A) B
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℚ)<2)] at h₄
  have := abs_nonneg A
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem collapse (hH : 24 ≤ H) (hb : |B-A| ≤ H)
    (hs : |y+z| ≤ H*|t|) (ht : t≠0)
    (hk : H^20000000000 < |K-A|) (he : (K-A)*t=(B-A)*(y+z)) : False := by
  have h₁ := mul_lt_mul_of_pos_right hk (abs_pos.mpr ht)
  rw [← abs_mul,he,abs_mul] at h₁
  have hp : 0 ≤ H := by linarith
  apply h₁.not_ge
  apply le_trans (mul_le_mul hb hs (abs_nonneg _) hp)
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ H) (by decide)) (abs_nonneg _)

theorem local_bound (hT : 24 ≤ (T:ℚ)) (hn : x^3+y^3+z^3=n)
    (ht : x+y+z=t) (h₀ : t≠0) (hi : t∈ZQ) (hy : y∈ZQ) (hz : z∈ZQ)
    (hnb : |n| ≤ T) (hnc : ∀ w : ℚ, w^3≠n)
    (ha : 4*|A| ≤ T) (hb : 4*|B| ≤ T) (hd : 4*|D| ≤ T)
    (ia : A∈ZQ) (ib : B∈ZQ) (id : D∈ZQ) (ik : K∈ZQ)
    (he : A*x+B*y+D*z=K*t) (hs : |y+z| ≤ T*|t|) :
    |K| ≤ (T:ℚ)^20000000001 := by
  by_contra! hk
  obtain ⟨ha',hb',hd',hm⟩ := coefficient_sizes ha hb hd
  have h := far hT ha' hk
  by_cases hc : B-D=0
  · have hh : D=B := (sub_eq_zero.mp hc).symm
    rw [hh] at he
    exact collapse hT hd' hs h₀ h (by linear_combination -he+A*ht)
  let m := (2*A-B-D)/(B-D)
  have e : (B-D)*m=2*A-B-D := mul_div_cancel₀ _ hc
  have ic := ZQ.sub_mem ib id
  have f : Inputs 1 m (B-D) (T:ℚ) := by
    refine ⟨hT,ic,hc,hb',by rwa [mul_one],?_,by rwa [mul_one],by rwa [e]⟩
    rw [e]
    exact ZQ.sub_mem (ZQ.sub_mem (ZQ.mul_mem (by simp) ia) ib) id
  have hu : (B-D)*(y-z)=2*(K-A)*t+(B-D)*m*(y+z) := by
    rw [e]
    linear_combination 2*he-2*A*ht
  exact one_ne_zero (near_flex f ic hc hb' (ZQ.sub_mem ik ia) hi h₀ hy hz
    hn hnb hnc (by rw [one_mul,← add_assoc,ht]) hu (near hT hb' hs h) h).1

#print axioms coefficient_sizes
#print axioms collapse
#print axioms local_bound


end
end Flux

end ThreeCubesResearch.QC
