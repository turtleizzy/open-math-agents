import HBMTranslatedHeckeLandauHorizontal

/-! Finite-difference Landau estimate for a disk tangent to the line
at horizontal coordinate -1/4. A zero within η/16 of the line reduces the
norm ratio by a factor at most 17/64. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauStep
open Complex Set Metric Finset HBMTranslatedHeckeLandauFactor HBMTranslatedHeckeLandauEstimate
  HBMTranslatedHeckeLandauHorizontal
open scoped Classical

def left (η : ℝ) : ℝ := -(1/4)+η
def right (η : ℝ) : ℝ := -(1/4)+4*η

theorem compare {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {M : ℝ} (mp : 1≤M)
    (hb : ∀ w∈outer,‖f w‖≤M) (free : ∀ w∈HBMTranslatedHeckeLandauFactor.inner,-(1/4)<w.re → f w≠0)
    {η : ℝ} (ep : 0<η) (eh : η≤1/32) :
    let V:=Real.log (M/‖f 0‖)
    let R:=‖f (right η)‖*Real.exp (error V*(3*η))
    ‖f (left η)‖≤R ∧
    (∀ b : ℝ,-(1/4)-η/16≤b → b≤ -(1/4) → f b=0 → ‖f (left η)‖≤(17/64)*R) := by
  intro V R
  obtain ⟨g,eq,cmp⟩ := remaining af fz mp hb
  let s:=left η
  let t:=right η
  have ss : ‖(s:ℂ)‖≤1/4 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le];dsimp [s,left];constructor <;> linarith
  have st : ‖(t:ℂ)‖≤1/4 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le];dsimp [t,right];constructor <;> linarith
  have diff : ‖(s:ℂ)-(t:ℂ)‖=3*η := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos];all_goals dsimp [s,t,left,right];linarith
  have c := cmp (s:ℂ) (t:ℂ) ss st
  rw [diff] at c
  have lim (u : ℂ) (hu : u∈roots f) : ‖(s:ℂ)-u‖≤‖(t:ℂ)-u‖ := by
    apply horizontal_norm
    · have ur : u.re≤ -(1/4) := by
        by_contra! above
        exact free u (mem_inner hu) above ((root_iff af fz (mem_inner hu)).1 hu)
      dsimp [s,left];linarith
    · dsimp [s,t,left,right];linarith
  have innerOuter {z : ℂ} (h : ‖z‖≤1/4) : z∈outer := mem_closedBall_zero_iff.2 (by linarith)
  have apply_bound (k : ℝ) (kp : 0≤k) (p : ‖factors f (s:ℂ)‖≤k*‖factors f (t:ℂ)‖) :
      ‖f (s:ℂ)‖≤k*R := by
    dsimp only [R]
    change ‖f (s:ℂ)‖≤k*(‖f (t:ℂ)‖*_)
    rw [eq _ (innerOuter ss),eq _ (innerOuter st),norm_mul,norm_mul]
    apply (mul_le_mul p c (norm_nonneg _) (by positivity)).trans_eq
    ring
  refine ⟨by simpa only [one_mul] using apply_bound 1 zero_le_one (by simpa only [one_mul] using product_bound af lim),?_⟩
  intro b bl bh bz
  have bi : (b:ℂ)∈HBMTranslatedHeckeLandauFactor.inner := by
    apply mem_closedBall_zero_iff.2;rw [Complex.norm_real,Real.norm_eq_abs,abs_le];constructor <;> linarith
  apply apply_bound _ (by norm_num)
  apply one_factor af lim ((root_iff af fz bi).2 bz) _ (by norm_num)
  rw [←Complex.ofReal_sub,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0≤s-b by dsimp [s,left];linarith),
    abs_of_nonneg (show 0≤t-b by dsimp [t,right];linarith)]
  dsimp [s,t,left,right];linarith

#print axioms compare
end ThreeCubesResearch.HBMTranslatedHeckeLandauStep
