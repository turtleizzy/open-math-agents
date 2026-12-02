import HBMTranslatedInterval
import Mathlib.Data.ZMod.ValMinAbs

/-! The Fourier error for a translated prime root line intersected with
an arbitrary discrete rectangle. All shifts are absorbed into the residue b. -/
namespace ThreeCubesResearch.HBMTranslatedRectangle
open HBMTranslatedInterval SplitPrimeFourier Finset ZMod AddChar

def rectangleCount {p : ℕ} (X Y : ℕ) (r b : ZMod p) : ℕ :=
  pointCount (fun ij : Fin X × Fin Y => (ij.1.val:ZMod p)-r*(ij.2.val:ZMod p)) b

noncomputable def weight {p : ℕ} (r t : ZMod p) : ℝ :=
  1/((t.valMinAbs.natAbs:ℝ)*( (t*r).valMinAbs.natAbs:ℝ))

private theorem seg_fin {p : ℕ} [NeZero p] (L : ℕ) (a : ZMod p) :
    spectrum (fun i : Fin L => (i.val:ZMod p)) a=segment L a 0 := by
  simp only [SplitPrimeFourier.spectrum,HBMTranslatedInterval.segment,zero_add]
  exact Fin.sum_univ_eq_sum_range (fun n : ℕ => stdAddChar (a*(n:ZMod p))) L

private theorem spec {p : ℕ} [NeZero p] (X Y : ℕ) (r t : ZMod p) :
    spectrum (fun ij : Fin X × Fin Y => (ij.1.val:ZMod p)-r*(ij.2.val:ZMod p)) t=
    segment X t 0*segment Y (-(t*r)) 0 := by
  have e : (fun ij : Fin X × Fin Y => (ij.1.val:ZMod p)-r*(ij.2.val:ZMod p))=
    (fun ij : Fin X × Fin Y => (ij.1.val:ZMod p)+(-r*(ij.2.val:ZMod p))) := by funext ij; ring
  rw [e,spectrum_prod (fun i : Fin X => (i.val:ZMod p)) (fun i : Fin Y => -r*(i.val:ZMod p)),seg_fin]
  congr 1
  rw [←seg_fin]
  apply sum_congr rfl
  intro _ _
  congr 1
  ring

private theorem segment_bound {p : ℕ} [NeZero p] (L : ℕ) {t : ZMod p} (ht : t≠0) :
    ‖segment L t 0‖≤(p:ℝ)/(2*t.valMinAbs.natAbs) := by
  have hj : t.valMinAbs≠0 := by simpa using ht
  have intbound := t.natAbs_valMinAbs_le
  have hz : (2*t.valMinAbs.natAbs:ℕ)≤p := by omega
  have hreal : |(t.valMinAbs:ℝ)|=(t.valMinAbs.natAbs:ℝ) := by rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
  have hq : |(t.valMinAbs:ℝ)|≤(p:ℝ)/2 := by rw [hreal]; exact (le_div_iff₀ (by norm_num)).2 (by exact_mod_cast (show t.valMinAbs.natAbs*2≤p by omega))
  have h := (norm_segment L t.valMinAbs (0:ZMod p) hj hq).trans (min_le_right ..)
  simpa only [coe_valMinAbs,hreal] using h

theorem error_unit {p : ℕ} [NeZero p] (X Y : ℕ) {r : ZMod p} (hr : IsUnit r) (b : ZMod p) :
    |(rectangleCount X Y r b:ℝ)-(X:ℝ)*Y/p|≤(p:ℝ)/4*∑ t ∈ univ.erase (0:ZMod p),weight r t := by
  let term (t : ZMod p) := segment X t 0*segment Y (-(t*r)) 0*stdAddChar (-(t*b))
  have inv : ∑ t : ZMod p,term t=(p:ℂ)*rectangleCount X Y r b := by
    simpa only [term,←spec,rectangleCount] using
      (inversion (fun ij : Fin X × Fin Y => (ij.1.val:ZMod p)-r*(ij.2.val:ZMod p)) b)
  have t0 : term 0=(X:ℂ)*Y := by simp [term,HBMTranslatedInterval.segment]
  have chopped : ∑ t ∈ univ.erase (0:ZMod p),term t=(p:ℂ)*rectangleCount X Y r b-(X:ℂ)*Y := by
    rw [←inv,←t0,←sum_erase_add _ _ (mem_univ (0:ZMod p))]
    ring
  have each {t : ZMod p} (ht : t ∈ univ.erase 0) : ‖term t‖≤(p:ℝ)^2/4*weight r t := by
    have ht0 := (mem_erase.1 ht).1
    have hu : -(t*r)≠0 := neg_ne_zero.mpr (hr.mul_left_eq_zero.not.2 ht0)
    simp only [term,norm_mul,show ‖stdAddChar (-(t*b))‖=1 from Circle.norm_coe _,mul_one]
    apply (mul_le_mul (segment_bound X ht0) (segment_bound Y hu) (norm_nonneg _) (by positivity)).trans
    rw [natAbs_valMinAbs_neg]
    dsimp only [weight]
    apply le_of_eq
    ring
  have control := (norm_sum_le (univ.erase (0:ZMod p)) term).trans (sum_le_sum (fun _ hi => each hi))
  rw [chopped,←mul_sum] at control
  have normEq : ‖(p:ℂ)*rectangleCount X Y r b-(X:ℂ)*Y‖=|(p:ℝ)*rectangleCount X Y r b-(X:ℝ)*Y| := by
    change ‖(p:ℂ)*rectangleCount X Y r b-(X:ℂ)*Y‖=‖(p:ℝ)*rectangleCount X Y r b-(X:ℝ)*Y‖
    simpa only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast] using Complex.norm_real ((p:ℝ)*rectangleCount X Y r b-(X:ℝ)*Y)
  rw [normEq] at control
  have hp : (0:ℝ)<p := by exact_mod_cast NeZero.pos p
  have fact : (p:ℝ)*((rectangleCount X Y r b:ℝ)-(X:ℝ)*Y/p)=(p:ℝ)*rectangleCount X Y r b-(X:ℝ)*Y := by field_simp
  rw [←fact,abs_mul,abs_of_pos hp] at control
  apply (le_of_mul_le_mul_left _ hp)
  convert control using 1
  ring

theorem error {p : ℕ} [Fact p.Prime] (X Y : ℕ) {r : ZMod p} (hr : r≠0) (b : ZMod p) :
    |(rectangleCount X Y r b:ℝ)-(X:ℝ)*Y/p|≤(p:ℝ)/4*∑ t ∈ univ.erase (0:ZMod p),weight r t :=
  error_unit X Y (isUnit_iff_ne_zero.2 hr) b

#print axioms error_unit
#print axioms error
end ThreeCubesResearch.HBMTranslatedRectangle
