import Dec28SAParameters

/-! Exact integral quadratic coordinates for all three moving quantities. -/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k C D r j z t Y d : ℤ} {U : Vec ℤ} {M V : Eis}

def tilt (C r j : ℤ) := C^2*j-r
def massForm (n C D r j : ℤ) :=
  W n C D + 3*C^2*(tilt C r j ^ 2 - r*tilt C r j + r^2)
def realForm (k C j z : ℤ) := 1+3*C^3*j^2+9*k*z

namespace Params

variable (p : Params n k C D U)

def first (r j : ℤ) := 3*r*(C+r^2) = (p.u*p.v)*j
def second (r j z : ℤ) := r*(3*p.q*r-2*p.l*p.H*j) = p.v*z
def third (r j t : ℤ) := 3*r*(p.q*p.G+3*C^2*r*j) = p.v*t
def pair (j z t : ℤ) := J (realForm k C j z) (p.J₀*j-t)

theorem real_linear (hj : p.first r j) :
    realBlock n C D r U.r U.s U.t = (p.u*p.v)^2*(1+3*C^3*j^2) +
      9*k*p.u^2*p.v*(r*(3*p.q*r-2*p.l*p.H*j)) := by
  rw [p.real_eq]
  unfold first at hj
  linear_combination
    (3*C^3*(3*r*(C+r^2)+(p.u*p.v)*j) - 18*k*p.l*p.H*p.u*r)*hj

theorem imag_linear (hj : p.first r j) :
    imagBlock n C D r U.r U.s U.t =
      (p.u*p.v)^2*(p.J₀*j) - p.u^2*p.v*(3*r*(p.q*p.G+3*C^2*r*j)) := by
  rw [p.imag_eq]
  unfold first at hj
  linear_combination (p.u*p.v*p.J₀ - 9*r^2*p.u*C^2)*hj

theorem third_mul (hj : p.first r j) (hz : p.second r j z) :
    3*r^2*(p.q*p.G+3*C^2*r*j) =
      p.v*(p.G*z + 3*C^2*p.u*j^2 + p.l*(k^3-4*n)*r*j) := by
  unfold first at hj
  unfold second at hz
  linear_combination p.G*hz + r*j*p.cross + 3*C^2*j*hj

theorem third_exists (hj : p.first r j) (hz : p.second r j z) :
    ∃ t : ℤ, p.third r j t := by
  have hh := p.third_mul hj hz
  have he : p.v ∣ 3*r^2*(p.q*p.G+3*C^2*r*j) := ⟨_,hh⟩
  have h : p.v ∣ r*(C+r^2) := by
    apply p.v_three.dvd_of_dvd_mul_left
    unfold first at hj
    rw [← mul_assoc,hj]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  let y := p.q*p.G+3*C^2*r*j
  change p.v ∣ 3*r*y
  apply p.v_C.dvd_of_dvd_mul_left
  rw [show C*(3*r*y) = r*(C+r^2)*(3*y)-r*(3*r^2*y) by ring]
  exact dvd_sub (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right he _)

theorem pair_eq (hj : p.first r j) (hz : p.second r j z)
    (ht : p.third r j t) :
    psi n C D r U = (A n C D:Eis)^2 * p.pair j z t := by
  unfold second at hz
  unfold third at ht
  rw [psi_eq,p.real_linear hj,p.imag_linear hj,hz,ht,← Int.cast_pow,p.prod_eq]
  apply QuadraticAlgebra.ext <;>
    simp only [pair,J,realForm,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] <;> ring

theorem second_exists (w : Row n C D r Y d M V U) (hj : p.first r j) :
    ∃ z : ℤ, p.second r j z := by
  have h := congrArg (fun Z : Eis => 2*Z.re-Z.im) w.pair
  rw [psi_eq,← Int.cast_pow,p.prod_eq] at h
  simp only [J,re_mul,im_mul,re_intCast,im_intCast,Int.cast_id] at h
  rw [p.real_linear hj] at h
  change p.v ∣ r*(3*p.q*r-2*p.l*p.H*j)
  apply p.v_unit.dvd_of_dvd_mul_left
  refine ⟨2*V.re-V.im-2*(1+3*C^3*j^2),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 p.u_ne) p.v_ne)
  linear_combination h

theorem tilt_eq (hj : p.first r j) : r*B n C D r = A n C D*tilt C r j := by
  unfold first at hj
  rw [← p.prod_eq] at hj
  unfold A at hj
  unfold B A tilt
  linear_combination C^2*hj

theorem mass_eq (hj : p.first r j) :
    N n (CubicBalance.G n C D r) = A n C D ^ 2*massForm n C D r j := by
  rw [norm_base,p.tilt_eq hj]
  unfold massForm
  ring

#print axioms real_linear
#print axioms imag_linear
#print axioms third_exists
#print axioms pair_eq
#print axioms second_exists
#print axioms tilt_eq
#print axioms mass_eq

end Params
end ThreeCubesResearch.CubicBalance.SkewAlgebra
