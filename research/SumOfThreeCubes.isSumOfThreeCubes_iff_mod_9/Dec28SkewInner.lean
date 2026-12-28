import Dec28SkewBound

/-! An explicit upper bound on the inner progression parameter, uniform in the multiplier. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k e C D Y d r : ℤ} {U : Vec ℤ} {T V : Eis}
open CREstimate

theorem Row.skew (w : Row n C D r Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) (ar : A n C D ∣ r) (eq : d=ell (T*V)) :
    ¬3∣ell T ∧ 2*C^3<D^3*T.norm ∧ (ell T*r)^2≤78400*C^2*T.norm := by
  have hi : 2*C^3<D^3*T.norm := lt_of_not_ge fun x => w.single_no_small h f x ar eq
  have p := abs_pos.mpr (w.parameter_ne h f)
  have le := Int.le_of_dvd p (show A n C D∣|r| by simpa using ar)
  obtain ⟨b,c⟩ := height_seed h f.ratio.2
  exact ⟨f.off_axis w,hi,w.skew_bound h f hi (by omega) eq⟩

theorem Row.skew_inner {t : ℤ} (w : Row n C D (A n C D*t) Y d T V U)
    (h : Data n C D U) (f : Frame n k C D e) (eq : d=ell (T*V)) :
    0<(ell T*t)^2 ∧ C^4*(ell T*t)^2≤313600*T.norm := by
  obtain ⟨a,_,b⟩ := w.skew h f (dvd_mul_right ..) eq
  have nt := right_ne_zero_of_mul (w.parameter_ne h f)
  have ns : ell T≠0 := fun x => a (x.symm ▸ dvd_zero _)
  have cp := h.cpos
  have u := pow_le_pow_left₀ (by positivity) (height_seed h f.ratio.2).2 2
  have v := mul_le_mul_of_nonneg_right u (sq_nonneg (ell T*t))
  refine ⟨sq_pos_of_ne_zero (mul_ne_zero ns nt),?_⟩
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos cp)
  linarith only [b,v]

#print axioms Row.skew
#print axioms Row.skew_inner

end ThreeCubesResearch.CubicBalance
