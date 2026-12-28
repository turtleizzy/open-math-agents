import Dec28SAShift

/-! The linear factor of the Eisenstein norm selected on every shifted split divisor. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d j z t b : ℤ} {U : Vec ℤ} {M V : Eis}

variable (p : Params n k C D U)

theorem J_diff : p.J₀-p.l*(k^3-4*n) = 3*p.u := by
  apply mul_left_cancel₀ (pow_ne_zero 3 (scale_pos n).ne')
  rw [show scaleTwo n ^ 3*(p.J₀-p.l*(k^3-4*n)) =
      scaleTwo n ^ 3*p.J₀-scaleTwo n ^ 3*p.l*(k^3-4*n) by ring,
    show scaleTwo n ^ 3*(3*p.u) = 3*(scaleTwo n ^ 3*p.u) by ring,
    p.J_eq,p.l_eq,p.parts.first]
  unfold Aone
  ring

theorem null_identity : 3*k*p.u*p.q*p.S-4*C^3-2*p.S*C^2 = -2*p.q^3*(k^3+2*n)*p.v := by
  have hs : scaleTwo n ^ 2*p.S=k*(2*k^3-20*n) := by
    unfold S
    rw [show scaleTwo n ^ 2*(p.q*p.G-3*C) =
      scaleTwo n*p.q*(scaleTwo n*p.G)-3*(scaleTwo n ^ 2*C) by ring,
      p.q_eq,p.G_eq,p.seed.chart.c]
    ring
  apply mul_left_cancel₀ (pow_ne_zero 6 (scale_pos n).ne')
  rw [show scaleTwo n ^ 6*(3*k*p.u*p.q*p.S-4*C^3-2*p.S*C^2) =
      3*k*(scaleTwo n ^ 3*p.u)*(scaleTwo n*p.q)*(scaleTwo n ^ 2*p.S)
        -4*(scaleTwo n ^ 2*C)^3-2*(scaleTwo n ^ 2*p.S)*(scaleTwo n ^ 2*C)^2 by ring,
    show scaleTwo n ^ 6*(-2*p.q^3*(k^3+2*n)*p.v) =
      -2*(scaleTwo n*p.q)^3*(k^3+2*n)*(scaleTwo n ^ 3*p.v) by ring,
    hs,p.q_eq,p.seed.chart.c,p.parts.first,p.parts.second]
  unfold Aone Atwo
  ring

theorem line_identity (hj : p.first r j) (hz : p.second r j z) (ht : p.third r j t) :
    p.G*realForm k C j z+9*k*r*(p.J₀*j-t) =
      p.G*(1+3*C^3*j^2)-27*k*p.u*j*tilt C r j := by
  have h : r*t = p.G*z + 3*C^2*p.u*j^2 + p.l*(k^3-4*n)*r*j := by
    apply mul_left_cancel₀ p.v_ne
    unfold third at ht
    linear_combination p.third_mul hj hz - r*ht
  unfold realForm tilt
  linear_combination -9*k*h+9*k*r*j*p.J_diff

theorem line_relation (hb : b ∣ p.v) (hr : b ∣ C+r^2)
    (hj : p.first r j) (hz : p.second r j z) (ht : p.third r j t) :
    b ∣ p.G*realForm k C j z+9*k*r*(p.J₀*j-t) := by
  have h := p.shift_tilt hb hr hz
  have h₁ : b ∣ 3*r*tilt C r j+p.S := by
    apply (p.v_C.of_isCoprime_of_dvd_left hb).dvd_of_dvd_mul_left
    rw [show C*(3*r*tilt C r j+p.S) = r*(3*C*tilt C r j-p.S*r)+p.S*(C+r^2) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hr _)
  have h₂ : b ∣ 3*C^3*j-p.q*p.G*r := by
    rw [show 3*C^3*j-p.q*p.G*r = 3*C*tilt C r j-p.S*r by unfold tilt S; ring]
    exact h
  have h₃ : 3*C^3 - (p.q*p.G)^2*C + 9*k*p.u*p.q*p.S =
      p.v*(2*C*k*p.q-6*p.q^3*(k^3+2*n)) := by
    rw [show p.q*p.G=p.S+3*C by unfold S; ring]
    linear_combination 3*p.null_identity - C*p.shift_square
  rw [p.line_identity hj hz ht]
  apply ((p.v_three.mul_right (p.v_C.pow_right (n:=3))).of_isCoprime_of_dvd_left
    hb).dvd_of_dvd_mul_left
  rw [show 3*C^3*(p.G*(1+3*C^3*j^2)-27*k*p.u*j*tilt C r j) =
      (3*C^3*j-p.q*p.G*r)*(p.G*(3*C^3*j+p.q*p.G*r)-27*k*p.u*tilt C r j) -
      (3*r*tilt C r j+p.S)*(9*k*p.u*p.q*p.G) +
      (C+r^2)*(p.G*(p.q*p.G)^2) +
      p.v*(p.G*(2*C*k*p.q-6*p.q^3*(k^3+2*n))) by linear_combination p.G*h₃]
  exact dvd_add (dvd_add (dvd_sub (dvd_mul_of_dvd_left h₂ _) (dvd_mul_of_dvd_left h₁ _))
    (dvd_mul_of_dvd_left hr _)) (dvd_mul_of_dvd_left hb _)

theorem line_row (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r) :
    ∃ E I : ℤ, V=J E I ∧ b ∣ p.G*E+9*k*r*I := by
  obtain ⟨j,z,t,hj,hz,ht,_,_,hv⟩ := p.coords_iff.mp w
  obtain ⟨_,_,h,_⟩ := p.local_iff.mp ⟨Y,d,M,V,w⟩
  have hr := cp.dvd_of_dvd_mul_left (dvd_trans hb h)
  exact ⟨_,_,hv,p.line_relation hb hr hj hz ht⟩

#print axioms J_diff
#print axioms null_identity
#print axioms line_identity
#print axioms line_relation
#print axioms line_row

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params
