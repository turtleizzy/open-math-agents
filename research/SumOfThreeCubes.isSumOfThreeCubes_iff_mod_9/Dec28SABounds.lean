import Dec28SALattice

/-! Two uniform estimates and the fixed-seed exceptional denominator. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

noncomputable section
namespace Point

variable {n : ℤ} (w : Point n)

theorem scale_ge (n : ℤ) : 1 ≤ (scaleTwo n:ℝ) := by
  unfold scaleTwo
  split <;> norm_num

theorem scale_le (n : ℤ) : (scaleTwo n:ℝ) ≤ 2 := by
  unfold scaleTwo
  split <;> norm_num

theorem m_eq : (w.m:ℝ) = (scaleTwo n:ℝ)^5*w.t := by
  unfold t inner
  field_simp [scale_ne (K:=ℝ) n]

theorem C_eq : (scaleTwo n:ℝ)^2*(w.C:ℝ) = w.K^4*a w.X := by
  have h : (scaleTwo n:ℝ)^2*(w.C:ℝ) = w.K^4 + 8*n*w.K := by
    unfold K
    exact_mod_cast w.frame.c
  rw [h,w.X_eq]
  unfold a
  ring

theorem norm_width : w.S^2 + 3*w.Z^2 = (w.τ*w.S)^2*w.width := by
  unfold width phase y
  field_simp [w.τ_ne,w.S_ne]
  ring

theorem width_bound : 1 ≤ 1254400*(w.K^4*w.width) := by
  have h : (w.C:ℝ)^4*(w.S*w.m)^2 ≤ 78400*(w.S^2+3*w.Z^2) := by
    unfold S Z
    have e : w.C^4*(ell w.M*w.m)^2 ≤ 78400*((ell w.M)^2+3*(diff w.M)^2) := by
      rw [ell_norm]
      linarith only [w.skew.2]
    exact_mod_cast e
  rw [w.norm_width] at h
  have hs : w.K^4*((w.C:ℝ)^4*(w.S*w.m)^2) =
      (scaleTwo n:ℝ)^2*a w.X ^ 4*(w.τ*w.S)^2 := by
    rw [w.m_eq]
    unfold τ
    linear_combination
      (scaleTwo n:ℝ)^2*w.K^4*w.t^2*w.S^2 *
        (((scaleTwo n:ℝ)^2*w.C)^3 + ((scaleTwo n:ℝ)^2*w.C)^2*(w.K^4*a w.X) +
          ((scaleTwo n:ℝ)^2*w.C)*(w.K^4*a w.X)^2 + (w.K^4*a w.X)^3) * w.C_eq
  have h₁ := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ w.K^4)
  rw [hs] at h₁
  have h₂ : (scaleTwo n:ℝ)^2*a w.X ^ 4 ≤ 78400*(w.K^4*w.width) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (mul_ne_zero w.τ_ne w.S_ne))
    linarith only [h₁]
  have ha : 1/2 ≤ a w.X := by
    unfold a
    linarith [(abs_lt.mp w.small).1]
  have h₃ := mul_le_mul (pow_le_pow_left₀ zero_le_one (scale_ge n) 2)
    (pow_le_pow_left₀ (by norm_num) ha 4) (by norm_num) (sq_nonneg _)
  linarith only [h₂,h₃]

theorem width_inv_bound : |(w.K^4*w.width)⁻¹| ≤ 1254400 := by
  have hp := mul_pos (pow_pos w.K_pos 4) w.width_pos
  rw [abs_of_pos (inv_pos.mpr hp),← one_div,div_le_iff₀ hp]
  exact w.width_bound

def growthConst (n : ℤ) : ℝ := 2048*(729*(n:ℝ)^4)^2

theorem growth (hn : 1 < |n|) : w.K^3 ≤ growthConst n*w.t^2 := by
  have g : w.K^3 ≤ 2*(729*(n:ℝ)^4*w.m)^2 := by
    unfold K
    exact_mod_cast w.row.inner_growth w.data w.frame hn
  rw [w.m_eq] at g
  have h : 0 ≤ (scaleTwo n:ℝ) := zero_le_one.trans (scale_ge n)
  have b := pow_le_pow_left₀ h (scale_le n) 10
  have l := mul_le_mul_of_nonneg_right b (sq_nonneg (729*(n:ℝ)^4*w.t))
  unfold growthConst
  linarith only [g,l]

theorem raw_gap : 1 < w.k^3-n := by
  have h := w.frame.big
  have hs := pow_le_pow_right₀ (show 1 ≤ w.k from w.k_pos) (by decide : 1 ≤ 3)
  rw [pow_one] at hs
  linarith [le_abs_self n,abs_nonneg n]

theorem numerator_coprime :
    IsCoprime (w.k^3-n) (27*w.k^3*(w.k^3+8*n)^2*(w.k^6+8*n^2)^2) := by
  have g := w.frame.cop
  have a : IsCoprime (w.k^3-n) 9 := by simpa using w.frame.split.three.pow_right (n:=2)
  have b : IsCoprime (w.k^3-n) 27 := by simpa using w.frame.split.three.pow_right (n:=3)
  have f : IsCoprime (w.k^3-n) (w.k^3+8*n) := by
    apply cop_mod (a.mul_right (g.pow_right (n:=3)))
    exact Int.modEq_iff_dvd.mpr ⟨-8,by ring⟩
  have l : IsCoprime (w.k^3-n) (w.k^6+8*n^2) := by
    apply cop_mod (a.mul_right (g.pow_right (n:=6)))
    exact Int.modEq_iff_dvd.mpr ⟨-8*(w.k^3+n),by ring⟩
  exact ((b.mul_right g.pow_right).mul_right f.pow_right).mul_right l.pow_right

theorem exceptional_nonintegral (m : ℤ) : w.K^3*exceptional w.X ≠ (m:ℝ) := by
  intro he
  rw [w.good.exceptional_eq,← mul_div_assoc] at he
  have dn := mul_ne_zero (mul_ne_zero (by norm_num : (16:ℝ) ≠ 0)
    (pow_ne_zero 3 w.good.hb)) w.good.hF
  rw [div_eq_iff dn] at he
  have ep : -27*w.K^3*(w.K^3+8*(n:ℝ))^2*(w.K^6+8*(n:ℝ)^2)^2 =
      16*(w.K^3-(n:ℝ))^3*(5*w.K^3+4*n)*(w.K^6-44*w.K^3*n+16*(n:ℝ)^2)*m := by
    rw [w.X_eq]
    unfold a u b F at he
    linear_combination w.K^18 * he
  unfold K at ep
  have ei : -27*w.k^3*(w.k^3+8*n)^2*(w.k^6+8*n^2)^2 =
      16*(w.k^3-n)^3*(5*w.k^3+4*n)*(w.k^6-44*w.k^3*n+16*n^2)*m := by
    exact_mod_cast ep
  have dv : w.k^3-n ∣ 27*w.k^3*(w.k^3+8*n)^2*(w.k^6+8*n^2)^2 :=
    ⟨-16*(w.k^3-n)^2*(5*w.k^3+4*n)*(w.k^6-44*w.k^3*n+16*n^2)*m,
      by linear_combination -ei⟩
  obtain ⟨a,b,h⟩ := w.numerator_coprime
  have ho : w.k^3-n ∣ 1 := h ▸ dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_right dv b)
  exact w.raw_gap.not_ge (Int.le_of_dvd (by decide) ho)

#print axioms width_bound
#print axioms width_inv_bound
#print axioms growth
#print axioms numerator_coprime
#print axioms exceptional_nonintegral

end Point
end
end ThreeCubesResearch.CubicBalance.SkewAlgebra
