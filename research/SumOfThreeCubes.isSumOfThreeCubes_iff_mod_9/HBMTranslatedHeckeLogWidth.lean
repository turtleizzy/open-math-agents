import HBMTranslatedHeckeLandauLift
import HBMTranslatedHeckeLogWidthConstants
import HBMTranslatedHeckePrincipalComparison

/-! A conductor-, unit-frequency- and height-uniform logarithmic
zero-free region for all nonquadratic finite characters over a cubic field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLogWidth
open NumberField NumberField.Units Complex Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift HBMTranslatedHeckePositivity
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckePolynomialWidth HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeLandauLift
  HBMTranslatedHeckeEulerTwoPoint
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem weighted_eq (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (x y : ℝ) :
    weighted Q ν x y=HBMTranslatedHeckePrincipalComparison.principal Q x^3 *
      size Q ν x y^4 * size Q (ν^2) x (2*y) := by
  unfold weighted HBMTranslatedHeckePrincipalComparison.principal size
  rw [show I*((2*y:ℝ):ℂ)=2*I*y by push_cast;ring]
  simp only [norm_mul,norm_pow]

theorem size_pos (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) {x : ℝ} (xp : 1<x) (y : ℝ) :
    0<size Q ν x y := norm_pos_iff.2 (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q ν)
      (s:=((x:ℂ)+I*y)) (by simpa using xp)).2

theorem double_parameter {q : ℕ} (t : Fin (rank K)→ℝ) (y : ℝ) :
    parameter q (fun i => 2*t i) (2*y)≤8*parameter q t y := by
  have n : ‖fun i => 2*t i‖=2*‖t‖ := by change ‖(2:ℝ) • t‖=2*‖t‖;rw [norm_smul];norm_num
  unfold parameter;rw [n,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (q:ℝ)*(2*(1+‖t‖))*(2*(2+|y|))^2 := by gcongr <;> linarith [norm_nonneg t]
    _ = _ := by ring

theorem zero_free (deg : Module.finrank ℚ K=3) :
    ∃ κ : ℝ,0<κ ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ^2≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (β y : ℝ),1-κ/(1+Real.log (parameter q t y))≤β →
      global (modulus (K:=K) q).val ν ((β:ℂ)+I*y)≠0 := by
  obtain ⟨A,a1,est⟩ := HBMTranslatedHeckeLandauLift.compare deg
  obtain ⟨ε,ep,pp⟩ := HBMTranslatedHeckePrincipalComparison.pole_strip K
  obtain ⟨k,kp,ck⟩ := HBMTranslatedHeckeLogWidthConstants.constants A ε a1 ep
  refine ⟨k/16,by positivity,?_⟩
  intro q inst ql χ nq t ν r β y bl
  let Q := (modulus (K:=K) q).val
  have nc : χ≠1 := by intro h;apply nq;simp [h]
  by_cases bh : 1<β
  · rw [euler deg _ _ _ (by simpa using bh)]
    exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q ν) (s:=((β:ℂ)+I*y)) (by simpa using bh)).2
  intro bz
  let P := parameter q t y
  let η := k/(1+Real.log P)
  let D := error (Real.log (8*A*P))
  let E := D*(3*η)
  have p1 : 1≤P := parameter_pos ql t y
  obtain ⟨yp,ys,ye,ee⟩ := ck P p1
  change 0<η at yp
  change η≤1/32 at ys
  change 4*η<ε at ye
  change Real.exp (15*η*D)≤4/3 at ee
  have up : 1<1+η := by linarith
  have vp : 1<1+4*η := by linarith
  have one (G : ℝ) (gp : 0<G) (gcap : G≤8*P) :
      Real.exp (error (Real.log (A*G))*(3*η))≤Real.exp E := by
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply log_error_mono
    apply Real.log_le_log (mul_pos (zero_lt_one.trans_le a1) gp)
    calc
      A*G ≤ A*(8*P) := mul_le_mul_of_nonneg_left gcap (zero_le_one.trans a1)
      _ = _ := by ring
  have hU : HBMTranslatedHeckePrincipalComparison.principal Q (1+η)≤5*
      HBMTranslatedHeckePrincipalComparison.principal Q (1+4*η) := by
    have h := pp Q (1+η) (1+4*η) up (by linarith) (by linarith)
    rw [add_sub_cancel_left,add_sub_cancel_left,show 4*η/η=4 by field_simp] at h
    norm_num at h
    exact (div_le_iff₀ (HBMTranslatedHeckePrincipalComparison.positive Q vp)).1 h
  have lowβ : 1-η/16≤β := by
    convert bl using 1
    dsimp only [η,P];ring
  have hL := (est q ql χ nc t ν r y η yp ys).2 β lowβ (le_of_not_gt bh) bz
  have hL' : size Q ν (1+η) y≤(17/64)*(size Q ν (1+4*η) y*Real.exp E) := by
    apply hL.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_left (one P (zero_lt_one.trans_le p1) (by linarith)) (norm_nonneg _)
  let v (i : Fin (rank K)) := 2*t i
  have hT := (est q ql (χ^2) nq v (ν^2) (square (modulus q) χ t ν r) (2*y) η yp ys).1
  have hT' : size Q (ν^2) (1+η) (2*y)≤ size Q (ν^2) (1+4*η) (2*y)*Real.exp E := by
    apply hT.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact one _ (zero_lt_one.trans_le (parameter_pos ql v (2*y))) (double_parameter t y)
  have anti := HBMTranslatedHeckeEulerTwoPoint.comparison Q ν up (show 1+η≤1+4*η by linarith) y
  rw [weighted_eq,weighted_eq] at anti
  apply HBMTranslatedHeckeLogWidthConstants.contradiction (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (HBMTranslatedHeckePrincipalComparison.positive Q vp) (size_pos Q ν vp y) (size_pos Q (ν^2) vp (2*y))
    hU hL' hT' _ anti
  rw [show 5*E=15*η*D by dsimp [E];ring]
  exact ee

#print axioms zero_free
end ThreeCubesResearch.HBMTranslatedHeckeLogWidth
