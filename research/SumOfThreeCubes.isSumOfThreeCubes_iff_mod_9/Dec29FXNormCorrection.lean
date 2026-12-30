import Dec29FXNormDouble
import Mathlib.Tactic.GCongr

/-! The simultaneous small-root and approximation estimate of Section 3. -/
namespace ThreeCubesResearch.FX.NormHeight
noncomputable section

theorem perturb {n W a c t : ℂ} (h : P n W a t c = 0) (v : ℂ) :
    ‖P n W a t (c+v)‖ ≤ ‖n‖*‖v‖*
      (‖n‖*(3*‖c‖^2+3*‖c‖*‖v‖+‖v‖^2)+3*‖a‖*‖t‖) := by
  rw [step,h,zero_add,norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg n)
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow]
  apply add_le_add_left
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_ofNat,norm_mul,norm_mul,Complex.norm_ofNat]

theorem adjust {n W a c t v : ℂ} {r : ℝ} (hn : n ≠ 0)
    (h : P n W a t c = 0) (r0 : 0 ≤ r)
    (fit : ‖v‖*(‖n‖*(3*‖c‖^2+3*‖c‖*‖v‖+‖v‖^2)+3*‖a‖*‖t‖) ≤ ‖t‖*r^2) :
    ∃ u : ℂ, ‖u‖ ≤ r ∧ P n W a (t+u) (c+v)=0 := by
  have bound : 3*‖P n W a t (c+v)‖ ≤ ‖3*n*t‖*r^2 := by
    simp only [norm_mul,Complex.norm_ofNat]
    linarith only [mul_le_mul_of_nonneg_left fit (norm_nonneg n),perturb h v]
  obtain ⟨u,hu,e⟩ := small_root (c := 3*n*(t^2-a*(c+v))) hn r0 bound
  exact ⟨u,hu,(shift _ _ _ _ _ _).trans e⟩

theorem slope {a c t u : ℂ} {r : ℝ}
    (double : t^2=a*c) (hu : ‖u‖ ≤ r) (v : ℂ) :
    ‖(t+u)^2-a*(c+v)‖ ≤ 2*‖t‖*r+r^2+‖a‖*‖v‖ := by
  have e : (t+u)^2-a*(c+v)=2*t*u+u^2-a*v := by linear_combination double
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  apply add_le_add_left
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  gcongr

theorem accuracy {n W a c t u v : ℂ} {r : ℝ}
    (double : t^2=a*c) (hu : ‖u‖ ≤ r) (zero : P n W a (t+u) (c+v)=0) (w : ℂ) :
    ‖P n W a (t+u+w) (c+v)‖ ≤ ‖n‖*(‖w‖^3+3*(‖t‖+r)*‖w‖^2+
      3*(2*‖t‖*r+r^2+‖a‖*‖v‖)*‖w‖) := by
  rw [shift,zero,add_zero]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  simp only [norm_mul,norm_pow,Complex.norm_ofNat]
  have a1 : ‖t+u‖ ≤ ‖t‖+r := (norm_add_le _ _).trans
    (by gcongr)
  have a2 := slope double hu v
  calc
    _ ≤ ‖n‖*‖w‖^3+3*‖n‖*(‖t‖+r)*‖w‖^2
        +3*‖n‖*(2*‖t‖*r+r^2+‖a‖*‖v‖)*‖w‖ := by gcongr
    _ = _ := by ring

theorem correction {n W a c t v : ℂ} {r : ℝ}
    (hn : n ≠ 0) (h : P n W a t c = 0) (double : t^2=a*c) (r0 : 0 ≤ r)
    (fit : ‖v‖*(‖n‖*(3*‖c‖^2+3*‖c‖*‖v‖+‖v‖^2)+3*‖a‖*‖t‖) ≤ ‖t‖*r^2) :
    ∃ T : ℂ, P n W a T (c+v)=0 ∧ ∀ w : ℂ,
      ‖P n W a (T+w) (c+v)‖ ≤ ‖n‖*(‖w‖^3+3*(‖t‖+r)*‖w‖^2+
        3*(2*‖t‖*r+r^2+‖a‖*‖v‖)*‖w‖) := by
  obtain ⟨u,hu,e⟩ := adjust hn h r0 fit
  exact ⟨t+u,e,accuracy double hu e⟩

#print axioms correction
end
end ThreeCubesResearch.FX.NormHeight
