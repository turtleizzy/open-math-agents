import HBMTranslatedHeckePrincipalContourBound

/-! Uniform zero-free integration rectangles for the pole-cleared principal Euler product. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalPerronStrip
open NumberField Complex Set Metric HBMTranslatedIdealCounting HBMTranslatedHeckePrincipalLandau
  HBMTranslatedHeckePrincipalOmittedContinuation
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem strip (deg : Module.finrank ℚ K=3) :
    ∃ k C : ℝ,0<k ∧ k≤1/64 ∧ 0<C ∧ ∀ (Q : NZ K) (T : ℝ) (_ : 0≤T),
      let W:=1+Real.log (parameter Q T)
      let L:=regularized deg Q
      ∀ s : ℂ,|s.im|≤T → 1-k/W≤ s.re → s.re≤1+1/32 →
        AnalyticAt ℂ L s ∧ L s≠0 ∧ ‖logDeriv L s‖≤C*W^2 := by
  obtain ⟨k₁,C,kp,cp,bd⟩:=HBMTranslatedHeckePrincipalContourBound.uniform deg
  obtain ⟨k₂,kq,free⟩:=HBMTranslatedHeckePrincipalZeroFree.omitted deg
  let k:=min (1/64) (min k₁ k₂)
  have pos : 0<k := lt_min (by norm_num) (lt_min kp kq)
  have ks : k≤1/64 := min_le_left _ _
  refine ⟨k,C,pos,ks,cp,?_⟩
  intro Q T tp W L s hh bl bh
  let V:=1+Real.log (parameter Q s.im)
  let U:=1+Real.log ((3+|s.im|)^3)
  have v1 : 1≤V := by dsimp [V];linarith [Real.log_nonneg (parameter_pos Q s.im)]
  have w1 : 1≤W := by dsimp [W];linarith [Real.log_nonneg (parameter_pos Q T)]
  have p1 : (1:ℝ)≤(3+|s.im|)^3 := one_le_pow₀ (by linarith [abs_nonneg s.im])
  have u1 : 1≤U := by dsimp [U];linarith [Real.log_nonneg p1]
  have uv : U≤V := by
    dsimp only [V,U];apply add_le_add_right;apply Real.log_le_log (zero_lt_one.trans_le p1)
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast positive Q)
  have vw : V≤W := by
    dsimp only [V,W];apply add_le_add_right
    apply Real.log_le_log (zero_lt_one.trans_le (parameter_pos Q s.im))
    unfold parameter;rw [abs_of_nonneg tp];gcongr
  have a1 : 1-k₁/V ≤ s.re := by
    have h : k/W≤k₁/V := div_le_div₀ kp.le ((min_le_right _ _).trans (min_le_left _ _)) (by linarith) vw
    linarith
  have a2 : 1-k₂/U ≤ s.re := by
    have h : k/W≤k₂/U := div_le_div₀ kq.le ((min_le_right _ _).trans (min_le_right _ _)) (by linarith) (uv.trans vw)
    linarith
  have lim : k/W≤1/64 := (div_le_self pos.le w1).trans ks
  have eq : (s.re:ℂ)+I*s.im=s := by rw [mul_comm,Complex.re_add_im]
  have h0:=free Q s.re s.im a2
  have h1:=bd Q s.im s.re a1 bh
  rw [eq] at h0 h1
  have hd : DifferentiableOn ℂ L {w : ℂ | 2/3<w.re} := fun w hw =>
    (regular_at deg Q w hw).differentiableWithinAt
  refine ⟨hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ (by
    change 2/3<s.re;linarith),h0,h1.trans ?_⟩
  change C*V^2≤C*W^2;gcongr

#print axioms strip
end ThreeCubesResearch.HBMTranslatedHeckePrincipalPerronStrip
