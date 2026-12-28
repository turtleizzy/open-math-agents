import Dec27CREstimateHeight
import Dec27CREstimateGap
import Dec28RelativeWindow

/-! A necessary upper bound on the parameter in any exact balanced
row, excluding every multiple of the single denominator in the
relative window of the normalized seed. -/
namespace ThreeCubesResearch.CubicBalance
open NormGrid EisensteinResidual QuadraticAlgebra CREstimate

variable {n C D e k r Y d L : ℤ} {U : Vec ℤ} {T V : Eis}

theorem Row.parameter_bound (w : Row n C D r Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) (small : D^3*T.norm≤2*C^3)
    (eq : d=(T*V).re+(T*V).im) :
    D^3 * |r|≤17920*C^4*k^2 := by
  have hc := h.cpos
  have hd := h.dpos
  have hp := (seed_large f).1
  have pk : 1≤k^2 := by nlinarith
  have up := mul_le_mul_of_nonneg_left pk (show 0≤C^4 by positivity)
  by_cases hr : 4*C≤|r|
  · have gap := estimate_gap w h f.ratio.2 hr (sq_nonneg k) (limit_norm f small) eq
    have lower := mul_le_mul_of_nonneg_right (nearest_gap f (T.norm*(T.re+T.im))) (abs_nonneg r)
    rw [←mul_assoc] at lower
    have hi := mul_le_mul_of_nonneg_right small (show 0≤C*k^2 by positivity)
    linarith only [up,gap,lower,hi]
  have dc : D<C := by
    have z := f.ratio.2
    nlinarith [mul_nonneg (abs_nonneg n) hd.le]
  have cmp := mul_le_mul (pow_le_pow_left₀ hd.le dc.le 3) (le_of_not_ge hr)
    (abs_nonneg r) (show 0≤C^3 by positivity)
  linarith only [up,cmp,show 0<C^4 by positivity]

theorem Row.short_parameter (w : Row n C D r Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) (small : D^3*T.norm≤2*C^3)
    (eq : d=(T*V).re+(T*V).im) : |r| < A n C D := by
  have hc := h.cpos
  have hd := h.dpos
  have hi := (height_seed h f.ratio.2).2
  have hq := (scale_limits f (scale_le f)).1
  have h₁ := w.parameter_bound h f small eq
  have h₂ := mul_le_mul_of_nonneg_right hq (show 0≤17920*C^3*k^2 by positivity)
  have h₃ := mul_lt_mul_of_pos_right (final_scale f) (show 0<D*C^3 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left hi (show 0≤D^3 by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0≤D^3 by positivity)
  linarith only [h₁,h₂,h₃,h₄]

theorem Row.parameter_ne (w : Row n C D r Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) : r≠0 := by
  rintro rfl
  have a : C=D*Y := by
    apply mul_right_cancel₀ (pow_ne_zero 2 h.anonzero)
    linear_combination w.base
  have dv : D∣(1:ℤ) := by
    obtain ⟨u,v,eq⟩ := h.cop
    exact ⟨u+v*Y,by linear_combination -eq+v*a⟩
  have dp := h.dpos
  have d₁ := Int.le_of_dvd (by decide : (0:ℤ)<1) dv
  have pk := (seed_large f).1
  have h2 := (scale_limits f (scale_le f)).2
  have h3 := pow_lt_pow_left₀ pk (by decide) (by decide : (3:ℕ)≠0)
  omega

theorem Row.single_no_small (w : Row n C D r Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) (small : D^3*T.norm≤2*C^3)
    (ar : A n C D∣r) : d≠(T*V).re+(T*V).im := by
  intro eq
  have p := abs_pos.mpr (w.parameter_ne h f)
  have le := Int.le_of_dvd p (show A n C D∣|r| by simpa using ar)
  exact (w.short_parameter h f small eq).not_ge le

theorem Row.single_no (w : Row n C D r Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) (pl : 0<L) (near : Near L (D^3*T.norm*(T.re+T.im)) (C^3))
    (ar : A n C D∣r) : d≠(T*V).re+(T*V).im := by
  have hc := h.cpos
  have hd := h.dpos
  have hm := EisensteinResidual.norm_nonneg T
  have p : 0≤D^3*T.norm := by positivity
  have ht := le_mul_of_one_le_left
    (abs_nonneg (D^3*T.norm*(T.re+T.im)-C^3)) (show 1≤L by omega)
  have above := le_abs_self (D^3*T.norm*(T.re+T.im)-C^3)
  have below := neg_le_abs (D^3*T.norm*(T.re+T.im)-C^3)
  have hh := near.bound
  have ps : 1≤T.re+T.im := by
    by_contra! bad
    have bad' := mul_nonpos_of_nonneg_of_nonpos p (show T.re+T.im≤0 by omega)
    linarith only [bad',ht,below,hh]
  apply w.single_no_small h f _ ar
  linarith only [ht,above,hh,le_mul_of_one_le_right p ps]

#print axioms Row.parameter_bound
#print axioms Row.short_parameter
#print axioms Row.single_no_small
#print axioms Row.single_no
end ThreeCubesResearch.CubicBalance
