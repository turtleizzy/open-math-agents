import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A coefficient obstruction for the bilinear substitution, and
the exponent choices for the three dyadic estimates. -/
namespace ThreeCubesResearch.HeightReview

theorem quartic {K : Type*} [Field K] [CharZero K] {a b c d t r l : K}
    (inv : a*d-b*c ≠ 0)
    (ha : a=t*r^4) (hb : b=4*t*r^3*l) (hz : 0=6*t*r^2*l^2)
    (hc : c=4*t*r*l^3) (hd : d=t*l^4) : False := by
  have h : t*r^2*l^2=0 := by
    apply (mul_eq_zero.mp (show (6:K)*(t*r^2*l^2)=0 by rw [show (6:K)*(t*r^2*l^2)=6*t*r^2*l^2 by ring, ←hz])).resolve_left
    norm_num
  apply inv
  rw [ha,hb,hc,hd]
  calc
    _ = -15*(t*r^2*l^2)^2 := by ring
    _ = 0 := by rw [h]; ring

theorem small_cofactor {j u w δ σ : ℚ} (pos : 0 < σ) (size : σ ≤ 1/1000)
    (cutoff : δ=2/27-10*σ) (h : j ≤ σ) (nonneg : 0 ≤ u) (height : u+w ≤ 1+δ) :
    j+w+3*u/4 ≤ 1-σ ∨
    (w ≤ 1-σ ∧ (1+j-w)/2 + 3*u ≤ 1-σ) ∨
    (3*j/2 + 3*u - 1/2 - 3*w/2 ≤ -7/4 ∧ 7/8+j+u ≤ 1-σ ∧ 2+2*w < 35/8) := by
  by_cases first : j+w+3*u/4 ≤ 1-σ
  · exact Or.inl first
  right
  by_cases second : w ≤ 1-σ
  · exact Or.inl ⟨second,by linarith⟩
  right
  exact ⟨by linarith, by linarith, by linarith⟩

theorem large_cofactor {j u w δ σ : ℚ} (pos : 0 < σ) (size : σ ≤ 1/1000)
    (cutoff : δ=2/27-10*σ) (h : 1-σ ≤ j) (height : u+w ≤ 1+δ)
    (shape : u ≤ 1/6+w/2-j/2) :
    σ+1+3*u-w/2 ≤ 1-σ := by
  linarith

end ThreeCubesResearch.HeightReview
