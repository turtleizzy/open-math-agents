import Dec28SACriterion

/-! Independent congruences for each denominator. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r j z b : ℤ} {U : Vec ℤ}

namespace Params

variable (p : Params n k C D U)

def liftTerm (r : ℤ) := p.q*(p.u*p.v)-2*p.l*p.H*(C+r^2)

theorem second_iff (hj : p.first r j) :
    (∃ z : ℤ, p.second r j z) ↔ p.v^2 ∣ r^2*p.liftTerm r := by
  change p.v ∣ r*(3*p.q*r-2*p.l*p.H*j) ↔ _
  have e : p.u*p.v*(r*(3*p.q*r-2*p.l*p.H*j)) = 3*(r^2*p.liftTerm r) := by
    unfold liftTerm
    unfold first at hj
    linear_combination 2*p.l*p.H*r*hj
  rw [← mul_dvd_mul_iff_left (mul_ne_zero p.u_ne p.v_ne),e,mul_assoc p.u,← sq]
  constructor
  · intro h
    exact (p.v_three.pow_left (m:=2)).dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left ..) h)
  intro h
  apply ((p.parts.coprime p.seed).pow_right).mul_dvd
  · rw [← e]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  exact dvd_mul_of_dvd_right h _

theorem local_iff :
    (∃ Y d : ℤ, ∃ M V : Eis, Row n C D r Y d M V U) ↔
      D ∣ C+3*r^2 ∧ p.u ∣ 3*r*(C+r^2) ∧ p.v ∣ r*(C+r^2) ∧
      p.v^2 ∣ r^2*p.liftTerm r := by
  rw [p.integral_iff]
  constructor
  · rintro ⟨hr,j,z,hj,hz⟩
    have h : p.u*p.v ∣ 3*r*(C+r^2) := ⟨j,hj⟩
    refine ⟨hr,dvd_trans (dvd_mul_right ..) h,?_,(p.second_iff hj).mp ⟨z,hz⟩⟩
    apply p.v_three.dvd_of_dvd_mul_left
    rw [← mul_assoc]
    exact dvd_trans (dvd_mul_left ..) h
  rintro ⟨hr,hu,hv,h⟩
  have h₁ : p.u*p.v ∣ 3*r*(C+r^2) := (p.parts.coprime p.seed).mul_dvd hu
    (by rw [mul_assoc]; exact dvd_mul_of_dvd_right hv _)
  obtain ⟨j,hj⟩ := h₁
  obtain ⟨z,hz⟩ := (p.second_iff hj).mpr h
  exact ⟨hr,j,z,hj,hz⟩

theorem v_k : IsCoprime p.v k := p.v_unit.of_mul_right_right

theorem v_two : IsCoprime p.v 2 :=
  p.v_unit.of_mul_right_left.of_isCoprime_of_dvd_right (by decide)

theorem v_lH : IsCoprime p.v (2*p.l*p.H) := by
  have cp : IsCoprime p.v (9*C^3) := by
    simpa using (p.v_three.pow_right (n:=2)).mul_right (p.v_C.pow_right (n:=3))
  have e : 9*C^3 ≡ 2*p.l*p.H*p.G [ZMOD p.v] :=
    Int.modEq_iff_dvd.mpr ⟨p.l*(k^3-4*n),by linear_combination p.cross⟩
  exact (cop_mod cp e).of_mul_right_left

theorem G_square : p.G^2 - 27*k^2*C = -2*scaleTwo n*p.v := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (scale_pos n).ne')
  rw [show scaleTwo n ^ 2*(p.G^2-27*k^2*C) =
      (scaleTwo n*p.G)^2-27*k^2*(scaleTwo n ^ 2*C) by ring,
    show scaleTwo n ^ 2*(-2*scaleTwo n*p.v) = -2*(scaleTwo n ^ 3*p.v) by ring,
    p.G_eq,p.seed.chart.c,p.parts.second]
  unfold Atwo
  ring

theorem v_G : IsCoprime p.v p.G := by
  have cp : IsCoprime p.v (27*k^2*C) := by
    simpa using ((p.v_three.pow_right (n:=3)).mul_right
      (p.v_k.pow_right (n:=2))).mul_right p.v_C
  have e : 27*k^2*C ≡ p.G^2 [ZMOD p.v] :=
    Int.modEq_iff_dvd.mpr ⟨-2*scaleTwo n,by rw [p.G_square]; ring⟩
  rw [sq p.G] at e
  exact (cop_mod cp e).of_mul_right_left

theorem liftTerm_root (hb : b ∣ p.v) (h : b^2 ∣ p.liftTerm r) : b ∣ C+r^2 := by
  apply (p.v_lH.of_isCoprime_of_dvd_left hb).dvd_of_dvd_mul_left
  rw [show 2*p.l*p.H*(C+r^2)=p.q*(p.u*p.v)-p.liftTerm r by unfold liftTerm; ring]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb _) _)
    (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) h)

theorem root_coprime (hb : b ∣ p.v) (h : b ∣ C+r^2) : IsCoprime b r := by
  have e : -C ≡ r^2 [ZMOD b] := Int.modEq_iff_dvd.mpr (by rw [sub_neg_eq_add,add_comm]; exact h)
  rw [sq r] at e
  exact (cop_mod (p.v_C.of_isCoprime_of_dvd_left hb).neg_right e).of_mul_right_left

#print axioms second_iff
#print axioms local_iff
#print axioms G_square
#print axioms liftTerm_root

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra
