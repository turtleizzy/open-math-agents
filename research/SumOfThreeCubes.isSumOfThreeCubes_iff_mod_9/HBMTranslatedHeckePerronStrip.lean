import HBMTranslatedHeckeContourBound
import HBMTranslatedHeckeRightVertical

/-! A single pair of field constants valid throughout the finite-height
integration rectangle. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePerronStrip
open NumberField NumberField.Units Complex Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePolynomialWidth
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem strip (deg : Module.finrank ℚ K=3) :
    ∃ k C : ℝ,0<k ∧ k≤1/64 ∧ 0<C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ^2≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (T : ℝ) (_ : 0≤T),let W:=1+Real.log (parameter q t T)
      let L:=global (modulus (K:=K) q).val ν
      ∀ s : ℂ,|s.im|≤T → 1-k/W≤ s.re → s.re≤1+1/32 →
        AnalyticAt ℂ L s ∧ L s≠0 ∧ ‖logDeriv L s‖≤C*W^2 := by
  obtain ⟨k₁,C,kp,cp,bd⟩ := HBMTranslatedHeckeContourBound.uniform deg
  obtain ⟨k₂,kq,free⟩ := HBMTranslatedHeckeLogWidth.zero_free deg
  let k:=min (1/64) (min k₁ k₂)
  have pos : 0<k := lt_min (by norm_num) (lt_min kp kq)
  have ks : k≤1/64 := min_le_left _ _
  refine ⟨k,C,pos,ks,cp,?_⟩
  intro q inst ql χ nq t ν r T tp W L s hh bl bh
  have nc : χ≠1 := by intro e;apply nq;simp [e]
  have p (y : ℝ) := parameter_pos ql t y
  let V:=1+Real.log (parameter q t s.im)
  have v1 : 1≤V := by dsimp [V];linarith [Real.log_nonneg (p s.im)]
  have w1 : 1≤W := by dsimp [W];linarith [Real.log_nonneg (p T)]
  have vw : V≤W := by
    dsimp only [V,W];apply add_le_add_right
    apply Real.log_le_log (zero_lt_one.trans_le (p s.im))
    unfold parameter;rw [abs_of_nonneg tp];gcongr
  have rad (a : ℝ) (ka : k≤a) : k/W≤a/V :=
    div_le_div₀ (pos.le.trans ka) ka (zero_lt_one.trans_le v1) vw
  have lim : k/W≤1/64 := (div_le_self pos.le w1).trans ks
  have a1 : 1-k₁/V ≤ s.re := by linarith [rad k₁ ((min_le_right _ _).trans (min_le_left _ _))]
  have a2 : 1-k₂/V ≤ s.re := by linarith [rad k₂ ((min_le_right _ _).trans (min_le_right _ _))]
  have eq : (s.re:ℂ)+I*s.im=s := by rw [mul_comm,Complex.re_add_im]
  have h0 := free q ql χ nq t ν r s.re s.im a2
  have h1 := bd q ql χ nq t ν r s.im s.re a1 bh
  rw [eq] at h0 h1
  have hd : DifferentiableOn ℂ L {w : ℂ | 2/3<w.re} := fun w hw =>
    (holomorphic deg q ql χ nc t ν r w hw).differentiableWithinAt
  refine ⟨hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ (by
    change 2/3<s.re;linarith),h0,h1.trans ?_⟩
  change C*V^2≤C*W^2;gcongr

#print axioms strip
end ThreeCubesResearch.HBMTranslatedHeckePerronStrip
