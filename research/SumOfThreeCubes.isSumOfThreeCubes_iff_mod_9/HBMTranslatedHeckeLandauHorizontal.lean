import HBMTranslatedHeckeLandauEstimate

/-! Horizontal comparison in a disk, retaining the full contribution of a
prescribed zero to the left of the Euler half-plane. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauHorizontal
open Complex Set Metric Finset HBMTranslatedHeckeLandauFactor HBMTranslatedHeckeLandauEstimate
open scoped Classical

theorem root_iff {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {w : ℂ}
    (wi : w∈HBMTranslatedHeckeLandauFactor.inner) : w∈roots f ↔ f w=0 := by
  rw [roots,Set.Finite.mem_toFinset,Function.mem_support]
  have h := count_order af fz w wi
  have z := (af w (HBMTranslatedHeckeLandauFactor.subset wi)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff
  constructor
  · intro d
    by_contra p
    rw [z.2 p] at h
    exact d (by exact_mod_cast h)
  · intro v d
    rw [d] at h
    exact (z.1 (by simpa using h.symm)) v

theorem horizontal_norm (u : ℂ) {s t : ℝ} (l : u.re≤s) (st : s≤t) :
    ‖(s:ℂ)-u‖≤‖(t:ℂ)-u‖ := by
  have a := Complex.sq_norm ((s:ℂ)-u)
  have b := Complex.sq_norm ((t:ℂ)-u)
  simp only [Complex.normSq_apply,Complex.sub_re,ofReal_re,Complex.sub_im,ofReal_im,zero_sub] at a b
  nlinarith [mul_nonneg (sub_nonneg.2 st) (show 0≤s+t-2*u.re by linarith),
    norm_nonneg ((s:ℂ)-u),norm_nonneg ((t:ℂ)-u)]

theorem product_bound {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) {s t : ℂ}
    (le : ∀ u∈roots f,‖s-u‖≤‖t-u‖) : ‖factors f s‖≤‖factors f t‖ := by
  rw [factor_prod af,factor_prod af,norm_prod,norm_prod]
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro u hu;rw [norm_pow,norm_pow];gcongr;exact le u hu

theorem one_factor {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) {s t w : ℂ} {k : ℝ}
    (le : ∀ u∈roots f,‖s-u‖≤‖t-u‖) (root : w∈roots f) (small : ‖s-w‖≤k*‖t-w‖) (kp : 0≤k) :
    ‖factors f s‖≤k*‖factors f t‖ := by
  have nn : zeros f w≠0 := (finite_support f).mem_toFinset.1 root
  have pos : 0<mult f w := by have n := nonnegative af w;unfold mult;omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [factor_prod af,factor_prod af,norm_prod,norm_prod,
    ←mul_prod_erase _ (fun u => ‖(s-u)^mult f u‖) root,
    ←mul_prod_erase _ (fun u => ‖(t-u)^mult f u‖) root,←mul_assoc]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [norm_pow,norm_pow,hn,pow_succ,pow_succ]
    calc
      _ ≤ ‖t-w‖^n*(k*‖t-w‖) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le w root) n) small
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · apply prod_le_prod (fun _ _ => norm_nonneg _)
    intro u hu;rw [norm_pow,norm_pow];gcongr;exact le u (Finset.mem_of_mem_erase hu)

def error (V : ℝ) := 320*(1+V+V/Real.log (4/3)*Real.log 8)

theorem remaining {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {M : ℝ} (mp : 1≤M)
    (hb : ∀ w∈outer,‖f w‖≤M) :
    ∃ g : ℂ→ℂ,(∀ w∈outer,f w=factors f w*g w) ∧
    ∀ s t : ℂ,‖s‖≤1/4 → ‖t‖≤1/4 →
      ‖g s‖≤‖g t‖*Real.exp (error (Real.log (M/‖f 0‖))*‖s-t‖) := by
  obtain ⟨g,ag,nz,eq,d⟩ := bound af fz mp hb
  have ti := total_le af fz mp (fun w hw => hb w (sphere_subset_closedBall hw))
  have der (w : ℂ) (hw : ‖w‖≤1/4) : ‖logDeriv g w‖≤error (Real.log (M/‖f 0‖)) := by
    apply (d w hw).trans
    unfold error;gcongr
  have small (w : ℂ) (hw : w∈closedBall 0 (1/4:ℝ)) : w∈ball 0 (3/8:ℝ) :=
    mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hw])
  obtain ⟨L,_,hd,val⟩ := HBMTranslatedHeckeLandauDisk.disk_log (R:=(3/8:ℝ)) (by norm_num)
    (ag.differentiableOn.mono (ball_subset_closedBall.trans HBMTranslatedHeckeLandauFactor.subset))
    (fun w hw => nz w (ball_subset_closedBall hw))
  refine ⟨g,eq,?_⟩
  intro s t ss st
  have sm := mem_closedBall_zero_iff.2 ss
  have tm := mem_closedBall_zero_iff.2 st
  have l := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℂ)
    (fun w hw => (hd w (small w hw)).differentiableAt)
    (fun w hw => (hd w (small w hw)).deriv ▸ der w (mem_closedBall_zero_iff.1 hw))
    (convex_closedBall (0:ℂ) (1/4:ℝ)) tm sm
  have dl := (Complex.re_le_norm (L s-L t)).trans l
  rw [Complex.sub_re] at dl
  rw [val s (small s sm),val t (small t tm),norm_mul,norm_mul,Complex.norm_exp,Complex.norm_exp,mul_assoc,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (norm_nonneg _)

#print axioms root_iff
#print axioms horizontal_norm
#print axioms one_factor
#print axioms remaining
end ThreeCubesResearch.HBMTranslatedHeckeLandauHorizontal
