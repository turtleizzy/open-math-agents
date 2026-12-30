import Dec30SupportFactor

/-! Scaling the center absorbs the finite local losses in the elimination formula. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {M u : ℤ}

structure Cut (D : ℤ) (A W : Vec) (B : ℕ) : Prop where
  noncube : coeff A 0≠0
  onPlane : polar (A-D • W) A=0
  cut : ∀ {t : ℤ}, (B:ℤ)∣t*A 0^2*polar (A-D • W) W → (B:ℤ)∣t*coeff A 0

theorem dilate (f : Fixed n D A E T) (H : ℤ) : Fixed n (H*D) (H • A) E T := by
  refine ⟨f.row,?_,f.pos,fun j i => ?_⟩
  · rw [Stride.cube_scale,f.level];ring
  · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,←mul_sub]
    exact dvd_mul_of_dvd_right (f.close j i) _

theorem coeff_scale (H : ℤ) (A : Vec) : coeff (H • A) 0=H^9*coeff A 0 := by
  simp only [coeff,Stride.cube_scale,Pi.smul_apply,smul_eq_mul]
  ring

theorem polar_scale (H D : ℤ) (A W : Vec) :
    polar (H • A-(H*D) • W) W=H*polar (A-D • W) W := by
  simp only [polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem cut_scaled (f : Fixed n D A E T) (g : coeff A 0≠0)
    (v : polar (A-D • W) A=0) (z : (B:ℤ)∣cube W-n)
    (h : (B:ℤ)∣M-u*(A 0-D*W 0)) (a : A 0≠0) (m : M≠0) :
    Cut (A 0*M*D) ((A 0*M) • A) W B := by
  let H := A 0*M
  refine ⟨?_,?_,?_⟩
  · rw [coeff_scale]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero a m)) g
  · simp only [polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at v ⊢
    linear_combination (A 0*M)^3*v
  intro t w
  rw [polar_scale,Pi.smul_apply,smul_eq_mul] at w
  have r : (B:ℤ)∣(t*H^3*A 0^2)*polar (A-D • W) W := by
    convert w using 1
    unfold H
    ring
  have k := eliminate (M:=B) (U:=A) (D:=D) (X:=W) rfl f.level v z r 0
  change (B:ℤ)∣(t*H^3*A 0^2)*coeff A 0*(A 0-D*W 0)^5 at k
  have l := fifth h k
  rw [coeff_scale]
  rw [show t*((A 0*M)^9*coeff A 0)=
    ((t*H^3*A 0^2)*coeff A 0*M^5)*(A 0^4*M) by unfold H;ring]
  exact dvd_mul_of_dvd_left l _

#print axioms dilate
#print axioms cut_scaled

end ThreeCubesResearch.Support
