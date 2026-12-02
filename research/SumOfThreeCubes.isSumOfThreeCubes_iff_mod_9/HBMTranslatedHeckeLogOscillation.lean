import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Logarithmic archimedean frequencies cost one power of the
frequency on supports separated from the coordinate hyperplanes. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLogOscillation
open Complex Finset
open scoped Classical NNReal

theorem log_gap {δ a b : ℝ} (dp : 0<δ) (da : δ≤a) (db : δ≤b) :
    |Real.log a-Real.log b|≤|a-b|/δ := by
  have one {u v : ℝ} (hu : δ≤u) (huv : u≤v) : Real.log v-Real.log u≤(v-u)/δ := by
    have up := dp.trans_le hu
    have vp := up.trans_le huv
    have h := Real.log_le_sub_one_of_pos (div_pos vp up)
    rw [Real.log_div vp.ne' up.ne'] at h
    calc
      _ ≤ v/u-1 := h
      _ = (v-u)/u := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.2 huv) dp hu
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.2 (Real.log_le_log (dp.trans_le da) h)),abs_of_nonpos (sub_nonpos.2 h),
      neg_sub,neg_sub]
    exact one da h
  · rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (dp.trans_le db) h)),abs_of_nonneg (sub_nonneg.2 h)]
    exact one db h

def phase (t : ℝ) : ℂ := exp (I*t)

theorem unit (t : ℝ) : ‖phase t‖=1 := by simp [phase,norm_exp]

theorem circular (u v : ℝ) : ‖phase u-phase v‖≤|u-v| := by
  have e : phase u-phase v=phase v*(phase (u-v)-1) := by
    rw [mul_sub,mul_one,phase,phase,phase,←exp_add];congr 2;push_cast;ring
  rw [e,norm_mul,unit,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

variable {E : Type*} [PseudoMetricSpace E] {ι : Type*} [Fintype ι]

def angle (g : ι→E→ℂ) (w : ι→ℝ) (x : E) := ∑ i,w i*Real.log ‖g i x‖

theorem frequency (g : ι→E→ℂ) (w : ι→ℝ) (k : ι→ℝ≥0) (gl : ∀ i,LipschitzWith (k i) (g i))
    {δ : ℝ≥0} (dp : 0<δ) (x y : E) (dx : ∀ i,(δ:ℝ)≤‖g i x‖) (dy : ∀ i,(δ:ℝ)≤‖g i y‖) :
    ‖phase (angle g w x)-phase (angle g w y)‖≤((∑ i,‖w i‖₊*k i)/δ:ℝ≥0)*dist x y := by
  apply (circular _ _).trans
  rw [angle,angle,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [NNReal.coe_div,NNReal.coe_sum,NNReal.coe_mul,coe_nnnorm,Real.norm_eq_abs]
  rw [sum_div,Finset.sum_mul]
  apply sum_le_sum;intro i _
  rw [←mul_sub,abs_mul]
  have h := (log_gap (by exact_mod_cast dp) (dx i) (dy i)).trans <|
    div_le_div_of_nonneg_right (abs_norm_sub_norm_le (g i x) (g i y)) δ.coe_nonneg
  have b := (gl i).dist_le_mul x y
  rw [dist_eq_norm] at b
  calc
    _ ≤ |w i| *((k i:ℝ)*dist x y/δ) := mul_le_mul_of_nonneg_left (h.trans (div_le_div_of_nonneg_right b δ.coe_nonneg)) (abs_nonneg _)
    _ = _ := by ring

theorem weighted (g : ι→E→ℂ) (w : ι→ℝ) (k : ι→ℝ≥0) (gl : ∀ i,LipschitzWith (k i) (g i))
    {δ : ℝ≥0} (dp : 0<δ) (F : E→ℂ) {L : ℝ≥0} (lip : LipschitzWith L F)
    (amp : ∀ x,‖F x‖≤1) (away : ∀ x,F x≠0 → ∀ i,(δ:ℝ)≤‖g i x‖) :
    LipschitzWith (L+(∑ i,‖w i‖₊*k i)/δ) (fun x => F x*phase (angle g w x)) := by
  apply LipschitzWith.of_dist_le_mul;intro x y
  have base := lip.dist_le_mul x y
  rw [dist_eq_norm] at base ⊢
  have old : (L:ℝ)*dist x y≤((L+(∑ i,‖w i‖₊*k i)/δ:ℝ≥0):ℝ)*dist x y :=
    mul_le_mul_of_nonneg_right (by rw [NNReal.coe_add];exact le_add_of_nonneg_right (NNReal.coe_nonneg _)) dist_nonneg
  by_cases hx : F x=0
  · simpa [hx,norm_mul,unit] using base.trans old
  by_cases hy : F y=0
  · simpa [hy,norm_mul,unit] using base.trans old
  have e : F x*phase (angle g w x)-F y*phase (angle g w y)=
      (F x-F y)*phase (angle g w x)+F y*(phase (angle g w x)-phase (angle g w y)) := by ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,unit,mul_one,NNReal.coe_add,add_mul]
  apply add_le_add base
  exact (mul_le_of_le_one_left (norm_nonneg _) (amp y)).trans (frequency g w k gl dp x y (away x hx) (away y hy))

#print axioms weighted
end ThreeCubesResearch.HBMTranslatedHeckeLogOscillation
