import HBMTranslatedHeckePerronTail
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Quantitative finite-height contour displacement. The left and right
vertical bounds and the horizontal bounds can be supplied independently. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePerronRectangle
open Complex MeasureTheory Set Metric intervalIntegral HBMTranslatedHeckePerronTail
open scoped Interval Classical

theorem rectangle (H : ℂ→ℂ) {a b T E : ℝ} (ab : a≤b) (tp : 0≤T)
    (hd : ∀ z : ℂ,a≤z.re → z.re≤b → -T≤z.im → z.im≤T → DifferentiableAt ℂ H z)
    (top : ∀ x∈Icc a b,‖H ((x:ℂ)+T*I)‖≤E)
    (bot : ∀ x∈Icc a b,‖H ((x:ℂ)+(-T:ℝ)*I)‖≤E) :
    ‖∫ y in -T..T,H ((b:ℂ)+y*I)‖≤‖∫ y in -T..T,H ((a:ℂ)+y*I)‖+2*E*(b-a) := by
  have tt : -T≤T := by linarith
  let z : ℂ:=⟨a,-T⟩
  let w : ℂ:=⟨b,T⟩
  have c := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H z w (fun u hu => by
    change u.re∈uIcc a b ∧ u.im∈uIcc (-T) T at hu
    rw [uIcc_of_le ab,uIcc_of_le tt] at hu
    exact (hd u hu.1.1 hu.1.2 hu.2.1 hu.2.2).differentiableWithinAt)
  let B:=∫ x in a..b,H ((x:ℂ)+(-T:ℝ)*I)
  let U:=∫ x in a..b,H ((x:ℂ)+T*I)
  let R:=∫ y in -T..T,H ((b:ℂ)+y*I)
  let L:=∫ y in -T..T,H ((a:ℂ)+y*I)
  change B-U+I*R-I*L=0 at c
  have eq : I*R=I*L+U-B := by linear_combination c
  have normR : ‖R‖=‖I*L+U-B‖ := by rw [←eq,norm_mul,Complex.norm_I,one_mul]
  have ub : ‖U‖≤E*(b-a) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => top x (by
      rw [uIoc_of_le ab] at hx;exact ⟨hx.1.le,hx.2⟩))).trans_eq
    rw [abs_of_nonneg (sub_nonneg.2 ab)]
  have bb : ‖B‖≤E*(b-a) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => bot x (by
      rw [uIoc_of_le ab] at hx;exact ⟨hx.1.le,hx.2⟩))).trans_eq
    rw [abs_of_nonneg (sub_nonneg.2 ab)]
  change ‖R‖≤‖L‖+2*E*(b-a)
  rw [normR]
  have l := norm_add_le (I*L) U
  rw [norm_mul,Complex.norm_I,one_mul] at l
  linarith [norm_sub_le (I*L+U) B]

theorem shift (H : ℂ→ℂ) {a b T L E R : ℝ} (ab : a≤b) (tp : 0<T) (lp : 0≤L) (rp : 0≤R)
    (hd : ∀ z : ℂ,a≤z.re → z.re≤b → -T≤z.im → z.im≤T → DifferentiableAt ℂ H z)
    (top : ∀ x∈Icc a b,‖H ((x:ℂ)+T*I)‖≤E)
    (bot : ∀ x∈Icc a b,‖H ((x:ℂ)+(-T:ℝ)*I)‖≤E)
    (left : ∀ y∈Icc (-T) T,‖H ((a:ℂ)+y*I)‖≤L*weight y)
    (right : ∀ y : ℝ,‖H ((b:ℂ)+y*I)‖≤R*weight y)
    (ri : Integrable (fun y : ℝ => H ((b:ℂ)+y*I))) :
    ‖∫ y : ℝ,H ((b:ℂ)+y*I)‖≤L*mass+2*E*(b-a)+2*R/T := by
  have bound := rectangle H ab tp.le hd top bot
  have t:=truncate ri rp tp right
  have l:=head lp tp.le left
  linarith

#print axioms rectangle
#print axioms shift
end ThreeCubesResearch.HBMTranslatedHeckePerronRectangle
