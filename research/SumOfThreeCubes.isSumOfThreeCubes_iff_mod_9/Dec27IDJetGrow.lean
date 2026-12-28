import Mathlib

/-! A uniform Newton correction for H(X Q³) in the polynomial ring. -/

open Polynomial

namespace ThreeCubesResearch.IDJetGrow

theorem taylor (H Y Z : ℚ[X]) :
    ∃ T, H.comp (Y+Z) = H.comp Y + (derivative H).comp Y * Z + Z^2*T := by
  induction H using Polynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add A B ha hb =>
      obtain ⟨U, hu⟩ := ha
      obtain ⟨V, hv⟩ := hb
      refine ⟨U+V, ?_⟩
      rw [add_comp, add_comp, map_add, add_comp, hu,hv]
      ring
  | monomial n a ha =>
      rw [pow_succ,←mul_assoc]
      obtain ⟨U, hu⟩ := ha
      refine ⟨U*(Y+Z) + (derivative (C a*X^n)).comp Y, ?_⟩
      rw [derivative_mul,derivative_X, mul_one, add_comp, mul_comp _ X,
          mul_comp (C a * X ^ n) X,mul_comp _ X, X_comp,X_comp,hu]
      ring

noncomputable def val (H Q : ℚ[X]) := H.comp (X*Q^3)

theorem lift (H Q E T : ℚ[X]) :
    ∃ U, val H (Q+E*T) = val H Q +
      E*T*(3*X*Q^2*(derivative H).comp (X*Q^3)) + E^2 * U := by
  let W := X*T*(3*Q^2+E*T*(3*Q+E*T))
  have eq : X*(Q+E*T)^3 = X*Q^3 + E*W := by dsimp [W]; ring
  obtain ⟨R, hr⟩ := taylor H (X*Q^3) (E*W)
  refine ⟨X*T^2*(3*Q+E*T)*(derivative H).comp (X*Q^3) + W^2*R, ?_⟩
  unfold val
  rw [eq,hr]
  dsimp [W]
  ring

theorem xcoprime {H : ℚ[X]} (h : H.eval 0 ≠ 0) : IsCoprime H X := by
  have dvd : X ∣ H-C (H.eval 0) := by simp [X_dvd_iff,coeff_zero_eq_eval_zero]
  obtain ⟨T, ht⟩ := dvd
  have hc : C ((H.eval 0)⁻¹) * C (H.eval 0) = (1:ℚ[X]) := by
    rw [←map_mul, inv_mul_cancel₀ h, map_one]
  refine ⟨C ((H.eval 0)⁻¹), - C ((H.eval 0)⁻¹)*T, ?_⟩
  linear_combination C ((H.eval 0)⁻¹) * ht + hc

theorem grow {H Q E : ℚ[X]} (h₀ : H.eval 0 ≠ 0)
    (hs : IsCoprime H (derivative H)) (he : H ∣ E)
    (hq : H ∣ Q-1) (hv : E ∣ val H Q) :
    ∃ A : ℚ[X], H ∣ A-1 ∧ H*E ∣ val H A := by
  obtain ⟨F,hf⟩ := he
  obtain ⟨R,hr⟩ := hv
  obtain ⟨S,hS⟩ := hq
  have hQ : Q=1+H*S := by linear_combination hS
  have eq : X*Q^3 = X+H*(X*S*(Q^2+Q+1)) := by rw [hQ]; ring
  obtain ⟨V,hV⟩ := taylor (derivative H) X (H*(X*S*(Q^2+Q+1)))
  rw [comp_X] at hV
  have hc : IsCoprime H ((derivative H).comp (X*Q^3)) := by
    rw [eq,hV]
    simp only [comp_X]
    have l := hs.add_mul_left_right
        ((derivative (derivative H)) * (X*S*(Q^2+Q+1)) +
          H*(X*S*(Q^2+Q+1))^2 * V)
    convert l using 1
    · rfl
    · ring
  have hq' : IsCoprime H Q := by
    rw [hQ]
    exact isCoprime_one_right.add_mul_left_right S
  have h₃ : IsCoprime H (3:ℚ[X]) := by
    refine ⟨0,C (1/3 : ℚ), ?_⟩
    have h : C (3:ℚ)=(3:ℚ[X]) := by exact map_ofNat C 3
    rw [zero_mul, zero_add,←h,←map_mul]
    norm_num
  obtain ⟨B,C',hbc⟩ := ((h₃.mul_right (xcoprime h₀)).mul_right
      (show IsCoprime H (Q^2) from hq'.pow_right)).mul_right hc
  obtain ⟨U,hU⟩ := lift H Q E (-R*C')
  refine ⟨Q+E*(-R*C'), ⟨S+F*(-R*C'), by rw [hf,hQ]; ring⟩,
          ⟨R*B+F*U, ?_⟩⟩
  rw [hU,hr,hf]
  linear_combination -H*F*R*hbc

#print axioms grow
end ThreeCubesResearch.IDJetGrow
