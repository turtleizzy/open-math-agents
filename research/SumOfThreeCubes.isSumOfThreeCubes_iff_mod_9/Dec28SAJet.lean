import Dec28SASteer

/-! Exact first-order displacement modulo the product of the step and the shifted factor. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra.Params

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CRSplit

variable {n k C D r j z t b h L : ℤ} {U : Vec ℤ} {M : Eis}
variable (p : Params n k C D U)

theorem t_exact (ht : p.third r j t) {t' : ℤ}
    (ht' : p.third (r+p.step h) (j+p.v*L) t') :
    t+9*C^2*r^2*L ≡ t' [ZMOD p.v*h] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨p.u*(3*p.q*p.G+9*C^2*(2*r+p.step h)*(j+p.v*L)),?_⟩
  apply mul_left_cancel₀ p.v_ne
  unfold third at ht ht'
  unfold step at ht' ⊢
  linear_combination ht - ht'

theorem jump_exact (hb : b ∣ p.v) (hr : b ∣ C+r^2) (h : ℤ) :
    54*C^4*h ≡ 9*C^2*r^2*p.jump r h [ZMOD b*h] := by
  have ha : b ∣ p.step h := by
    rw [p.step_mul]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hb _) _
  have e : -C ≡ r^2 [ZMOD b] := Int.modEq_iff_dvd.mpr
    (by rw [sub_neg_eq_add,add_comm]; exact hr)
  let L := 3*(C+3*r^2+3*r*p.step h+p.step h^2)
  have f : -6*C ≡ L [ZMOD b] := by
    rw [Int.modEq_iff_dvd,show L - -6*C =
        9*(C+r^2)+3*p.step h*(3*r+p.step h) by unfold L; ring]
    exact dvd_add (dvd_mul_of_dvd_right hr _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ha _) _)
  rw [show 54*C^4=9*C^2*(-C)*(-6*C) by ring,
    show p.jump r h=L*h by unfold L jump; ring,← mul_assoc (9*C^2*r^2)]
  exact ((e.mul_left (9*C^2)).mul f).mul_right'

theorem step_exact (hb : b ∣ p.v) (r h : ℤ) :
    r ≡ r+p.step h [ZMOD b*h] := by
  rw [Int.modEq_iff_dvd,add_sub_cancel_left,p.step_mul]
  exact dvd_mul_of_dvd_right (mul_dvd_mul hb (dvd_refl _)) _

theorem j_exact (hb : b ∣ p.v) (r j h : ℤ) : j ≡ j+p.v*p.jump r h [ZMOD b*h] := by
  rw [Int.modEq_iff_dvd,add_sub_cancel_left]
  exact mul_dvd_mul hb (dvd_mul_of_dvd_left (dvd_mul_left ..) _)

theorem I_exact (hb : b ∣ p.v) (hr : b ∣ C+r^2) (ht : p.third r j t) {t' : ℤ}
    (ht' : p.third (r+p.step h) (j+p.v*p.jump r h) t') :
    p.J₀*j-t-54*C^4*h ≡ p.J₀*(j+p.v*p.jump r h)-t' [ZMOD b*h] := by
  have he := (p.t_exact ht ht').of_dvd (mul_dvd_mul hb (dvd_refl _))
  have e := ((p.jump_exact hb hr h).add_left t).trans he
  rw [sub_sub]
  exact ((p.j_exact hb r j h).mul_left p.J₀).sub e

def projSlope (M : Eis) (r : ℤ) := 3*p.G*diff M-9*k*r*ell M

theorem slope_unit (hb : b ∣ p.v) (hr : b ∣ C+r^2) (hm : IsCoprime b M.norm) :
    IsCoprime b (p.projSlope M r) := by
  have hg : 12*p.G^2*M.norm ≡
      p.projSlope M r*(3*p.G*diff M+9*k*r*ell M) [ZMOD b] := by
    rw [Int.modEq_iff_dvd]
    rw [show p.projSlope M r*(3*p.G*diff M+9*k*r*ell M)-12*p.G^2*M.norm =
        6*scaleTwo n*p.v*ell M^2-81*k^2*(C+r^2)*ell M^2 by
      unfold projSlope
      linear_combination 3*p.G^2*ell_norm M - 3*ell M^2*p.G_square]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _)
  have cp : IsCoprime p.v 12 := by
    simpa using (p.v_two.pow_right (n:=2)).mul_right p.v_three
  have hp := (cp.mul_right (p.v_G.pow_right (n:=2))).of_isCoprime_of_dvd_left hb
  exact (cop_mod (hp.mul_right hm) hg).of_mul_right_left

theorem proj_exact (hb : b ∣ p.v) (hr : b ∣ C+r^2)
    (hj : p.first r j) (hz : p.second r j z) (ht : p.third r j t)
    {z' t' : ℤ} (hz' : p.second (r+p.step h) (j+p.v*p.jump r h) z')
    (ht' : p.third (r+p.step h) (j+p.v*p.jump r h) t') (M : Eis) :
    p.G*ell (M*p.pair j z t)-p.projSlope M r*(54*C^4*h) ≡
      p.G*ell (M*p.pair (j+p.v*p.jump r h) z' t') [ZMOD b*h] := by
  let j' := j+p.v*p.jump r h
  let r' := r+p.step h
  have ej : j ≡ j' [ZMOD b*h] := p.j_exact hb r j h
  have er : r ≡ r' [ZMOD b*h] := p.step_exact hb r h
  have eT := (ej.mul_left (C^2)).sub er
  have ef := ((((ej.pow 2).mul_left (3*C^3)).add_left 1).mul_left p.G).sub
    ((ej.mul_left (27*k*p.u)).mul eT)
  have el : p.G*realForm k C j z+9*k*r*(p.J₀*j-t) ≡
      p.G*realForm k C j' z'+9*k*r'*(p.J₀*j'-t') [ZMOD b*h] := by
    rw [p.line_identity hj hz ht,p.line_identity (p.jump_step hj h) hz' ht']
    exact ef
  have ei := p.I_exact hb hr ht ht'
  have ee := el.dvd
  have ea := er.dvd
  have eb := ei.dvd
  unfold pair
  rw [ell_J,ell_J,Int.modEq_iff_dvd]
  rw [show p.G*(ell M*realForm k C j' z'+3*diff M*(p.J₀*j'-t'))-
      (p.G*(ell M*realForm k C j z+3*diff M*(p.J₀*j-t))-p.projSlope M r*(54*C^4*h)) =
      ell M*((p.G*realForm k C j' z'+9*k*r'*(p.J₀*j'-t'))-
        (p.G*realForm k C j z+9*k*r*(p.J₀*j-t))) +
      p.projSlope M r*((p.J₀*j'-t')-(p.J₀*j-t-54*C^4*h)) -
      9*k*ell M*(p.J₀*j'-t')*(r'-r) by unfold projSlope; ring]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right ee _) (dvd_mul_of_dvd_right eb _))
    (dvd_mul_of_dvd_right ea _)

#print axioms t_exact
#print axioms I_exact
#print axioms slope_unit
#print axioms proj_exact

end ThreeCubesResearch.CubicBalance.SkewAlgebra.Params
