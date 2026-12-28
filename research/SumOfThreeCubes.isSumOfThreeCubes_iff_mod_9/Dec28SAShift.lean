import Dec28SAPrimitive

/-! Arithmetic on the shifted part of the second sextic factor. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r Y d j z b : ℤ} {U : Vec ℤ} {M V : Eis}

variable (p : Params n k C D U)

def S := p.q*p.G-3*C

theorem shift_square : p.S^2-6*C^2 = -2*k*p.q*p.v := by
  unfold S
  apply mul_left_cancel₀ (pow_ne_zero 4 (scale_pos n).ne')
  rw [show scaleTwo n ^ 4*((p.q*p.G-3*C)^2-6*C^2) =
      (scaleTwo n*p.q*(scaleTwo n*p.G)-3*(scaleTwo n ^ 2*C))^2-
        6*(scaleTwo n ^ 2*C)^2 by ring,
    show scaleTwo n ^ 4*(-2*k*p.q*p.v) = -2*k*(scaleTwo n*p.q)*(scaleTwo n ^ 3*p.v) by ring,
    p.q_eq,p.G_eq,p.seed.chart.c,p.parts.second]
  unfold Atwo
  ring

theorem shift_tilt (hb : b ∣ p.v) (hr : b ∣ C+r^2) (hz : p.second r j z) :
    b ∣ 3*C*tilt C r j-p.S*r := by
  have h₁ : b ∣ 3*p.q*r-2*p.l*p.H*j :=
    (p.root_coprime hb hr).dvd_of_dvd_mul_left (dvd_trans hb (show p.v ∣ _ from ⟨z,hz⟩))
  apply (p.v_three.of_isCoprime_of_dvd_left hb).dvd_of_dvd_mul_left
  rw [show 3*(3*C*tilt C r j-p.S*r) =
      -(p.G*(3*p.q*r-2*p.l*p.H*j))-p.l*(k^3-4*n)*p.v*j by
    unfold S tilt
    linear_combination -j*p.cross]
  exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right h₁ _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)

theorem shift_base (hb : b ∣ p.v) (hr : b ∣ C+r^2) (hz : p.second r j z) :
    b ∣ 2*C+3*tilt C r j ^ 2 := by
  have h := p.shift_tilt hb hr hz
  have cp := (p.v_three.mul_right (p.v_C.pow_right (n:=2))).of_isCoprime_of_dvd_left hb
  apply cp.dvd_of_dvd_mul_left
  rw [show 3*C^2*(2*C+3*tilt C r j ^ 2) =
      (3*C*tilt C r j + p.S*r)*(3*C*tilt C r j-p.S*r) +
        6*C^2*(C+r^2) + r^2*(-2*k*p.q*p.v) by
    linear_combination r^2*p.shift_square]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hr _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hb _) _)

theorem shift_mass (hb : b ∣ p.v) (hr : b ∣ C+r^2) (hz : p.second r j z) :
    C^2*(p.S-3*C) ≡ massForm n C D r j [ZMOD b] := by
  have h := p.shift_tilt hb hr hz
  have h₁ : b ∣ 3*r*tilt C r j+p.S := by
    apply (p.v_C.of_isCoprime_of_dvd_left hb).dvd_of_dvd_mul_left
    rw [show C*(3*r*tilt C r j+p.S) = r*(3*C*tilt C r j-p.S*r)+p.S*(C+r^2) by ring]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right hr _)
  have ha : b ∣ A n C D := by rw [p.prod_eq]; exact dvd_mul_of_dvd_right hb _
  rw [Int.modEq_iff_dvd,show massForm n C D r j-C^2*(p.S-3*C) =
      C^2*((2*C+3*tilt C r j ^ 2)-(3*r*tilt C r j+p.S)+3*(C+r^2))-A n C D by
    unfold massForm W A; ring]
  exact dvd_sub (dvd_mul_of_dvd_right
    (dvd_add (dvd_sub (p.shift_base hb hr hz) h₁) (dvd_mul_of_dvd_right hr _)) _) ha

theorem shift_unit (hb : b ∣ p.v) (hr : b ∣ C+r^2) (hz : p.second r j z) :
    IsCoprime b (massForm n C D r j) := by
  have h : - (3*C^2) ≡ (p.S-3*C)*(p.S+3*C) [ZMOD p.v] :=
    Int.modEq_iff_dvd.mpr ⟨-2*k*p.q,by linear_combination p.shift_square⟩
  have cp := cop_mod (p.v_three.mul_right (p.v_C.pow_right (n:=2))).neg_right h
  exact cop_mod (((p.v_C.pow_right (n:=2)).mul_right
    cp.of_mul_right_left).of_isCoprime_of_dvd_left hb) (p.shift_mass hb hr hz)

theorem shift_row (w : Row n C D r Y d M V U) (hb : b ∣ p.v) (cp : IsCoprime b r) :
    b ∣ D*Y+C ∧ IsCoprime b (D^3*M.norm*d) ∧ b ∣ V.norm := by
  obtain ⟨j,z,t,hj,hz,_,hy,hd,_⟩ := p.coords_iff.mp w
  obtain ⟨_,_,hv,_⟩ := p.local_iff.mp ⟨Y,d,M,V,w⟩
  have hr := cp.dvd_of_dvd_mul_left (dvd_trans hb hv)
  have he : b ∣ D*Y+C := by
    rw [← hy,show C+3*tilt C r j ^ 2+C=2*C+3*tilt C r j ^ 2 by ring]
    exact p.shift_base hb hr hz
  have hm : IsCoprime b (D^3*M.norm*d) := by
    rw [show D^3*M.norm*d=M.norm*(D^3*d) by ring,← hd]
    exact p.shift_unit hb hr hz
  refine ⟨he,hm,?_⟩
  apply hm.dvd_of_dvd_mul_left
  have ha : b ∣ A n C D := by rw [p.prod_eq]; exact dvd_mul_of_dvd_right hb _
  have eq := w.eq
  rw [map_mul] at eq
  rw [show D^3*M.norm*d*V.norm =
      (D*Y+C)*((D*Y)^2-D*Y*C+C^2)-A n C D by
    unfold A
    linear_combination -D^3*eq]
  exact dvd_sub (dvd_mul_of_dvd_left he _) ha

#print axioms shift_square
#print axioms shift_tilt
#print axioms shift_base
#print axioms shift_mass
#print axioms shift_unit
#print axioms shift_row

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params
