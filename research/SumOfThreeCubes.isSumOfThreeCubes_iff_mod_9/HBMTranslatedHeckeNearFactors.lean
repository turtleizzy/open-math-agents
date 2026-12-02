import HBMTranslatedHeckeLandauStep

/-! Horizontal contraction with every nearby zero counted with its
full analytic multiplicity. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeNearFactors
open Complex Finset Metric HBMTranslatedHeckeLandauFactor HBMTranslatedHeckeLandauEstimate
  HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeLandauStep
open scoped Classical

def nearCount (f : ℂ→ℂ) (η : ℝ) := ∑ u∈roots f, if ‖u+1/4‖≤η/16 then mult f u else 0

theorem close {η : ℝ} (ep : 0<η) {u : ℂ} (near : ‖u+1/4‖≤η/16) :
    ‖((left η:ℝ):ℂ)-u‖≤(1/3)*‖((right η:ℝ):ℂ)-u‖ := by
  have a : ((left η:ℝ):ℂ)-u=(η:ℂ)-(u+1/4) := by push_cast [left];ring
  have b : ((4*η:ℝ):ℂ)=(((right η:ℝ):ℂ)-u)+(u+1/4) := by push_cast [right];ring
  have l:=norm_sub_le (η:ℂ) (u+1/4)
  have r:=norm_add_le (((right η:ℝ):ℂ)-u) (u+1/4)
  rw [←b,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at r
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ep] at l
  rw [a];linarith

theorem contraction {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) {η : ℝ} (ep : 0<η)
    (le : ∀ u∈roots f,‖((left η:ℝ):ℂ)-u‖≤‖((right η:ℝ):ℂ)-u‖) :
    ‖factors f (left η)‖≤(1/3:ℝ)^nearCount f η*‖factors f (right η)‖ := by
  let s:ℂ:=left η
  let t:ℂ:=right η
  let n (u : ℂ) := if ‖u+1/4‖≤η/16 then mult f u else 0
  have b (u : ℂ) (hu : u∈roots f) :
      ‖(s-u)^mult f u‖≤(1/3:ℝ)^(n u)*‖(t-u)^mult f u‖ := by
    rw [norm_pow,norm_pow]
    by_cases near : ‖u+1/4‖≤η/16
    · dsimp only [n];rw [if_pos near,←mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (close ep near) _
    · dsimp only [n];rw [if_neg near,pow_zero,one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) (le u hu) _
  rw [factor_prod af,factor_prod af,norm_prod,norm_prod]
  change ∏ u∈roots f,‖(s-u)^mult f u‖≤(1/3:ℝ)^(∑ u∈roots f,n u)*∏ u∈roots f,‖(t-u)^mult f u‖
  rw [←Finset.prod_pow_eq_pow_sum (roots f) n,←Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) b

theorem two {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {M : ℝ} (mp : 1≤M)
    (hb : ∀ w∈outer,‖f w‖≤M) (free : ∀ w∈HBMTranslatedHeckeLandauFactor.inner,-(1/4)<w.re → f w≠0)
    {η : ℝ} (ep : 0<η) (eh : η≤1/32) (many : 2≤nearCount f η) :
    let V:=Real.log (M/‖f 0‖)
    ‖f (left η)‖≤(1/9)*(‖f (right η)‖*Real.exp (error V*(3*η))) := by
  intro V
  obtain ⟨g,eq,cmp⟩ := remaining af fz mp hb
  let s:=left η
  let t:=right η
  have ss : ‖(s:ℂ)‖≤1/4 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le];dsimp [s,left];constructor <;> linarith
  have st : ‖(t:ℂ)‖≤1/4 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_le];dsimp [t,right];constructor <;> linarith
  have diff : ‖(s:ℂ)-(t:ℂ)‖=3*η := by
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos];all_goals dsimp [s,t,left,right];linarith
  have c:=cmp (s:ℂ) (t:ℂ) ss st;rw [diff] at c
  have le (u : ℂ) (hu : u∈roots f) : ‖(s:ℂ)-u‖≤‖(t:ℂ)-u‖ := by
    apply horizontal_norm
    · have ur : u.re≤ -(1/4) := by by_contra! above;exact free u (mem_inner hu) above ((root_iff af fz (mem_inner hu)).1 hu)
      dsimp [s,left];linarith
    · dsimp [s,t,left,right];linarith
  have h:=contraction af ep le
  have num : (1/3:ℝ)^nearCount f η≤1/9 := by
    have z:=pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1:ℝ)/3≤1) many
    norm_num at z ⊢;exact z
  have innerOuter {z : ℂ} (w : ‖z‖≤1/4) : z∈outer := mem_closedBall_zero_iff.2 (by linarith)
  rw [eq _ (innerOuter ss),eq _ (innerOuter st),norm_mul,norm_mul]
  apply (mul_le_mul (h.trans (mul_le_mul_of_nonneg_right num (norm_nonneg _))) c (norm_nonneg _) (by positivity)).trans_eq
  ring

#print axioms two
end ThreeCubesResearch.HBMTranslatedHeckeNearFactors
