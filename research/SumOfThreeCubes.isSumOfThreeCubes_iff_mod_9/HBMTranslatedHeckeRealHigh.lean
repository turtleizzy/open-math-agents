import HBMTranslatedHeckeRealRegionCore
import HBMTranslatedHeckeRealLine

/-! Effective logarithmic zero-free strips for real ideal characters
outside an interval of order inverse log conductor about the real axis. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRealHigh
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeRealRegionCore
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeLandauHorizontal
  HBMTranslatedHeckePrincipalOmittedContinuation
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem double (Q : NZ K) (y : ℝ) :
    HBMTranslatedHeckePrincipalLandau.parameter Q (2*y)≤8*HBMTranslatedHeckePrincipalLandau.parameter Q y := by
  unfold HBMTranslatedHeckePrincipalLandau.parameter
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have b : (3+2*|y|)^3≤(2*(3+|y|))^3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  apply (mul_le_mul_of_nonneg_left b (show 0≤(norm K Q:ℝ) by positivity)).trans_eq
  ring

theorem principal (deg : Module.finrank ℚ K=3) :
    ∃ k : ℝ,0<k ∧ ∀ (Q : NZ K) (β y : ℝ),let P:=HBMTranslatedHeckePrincipalLandau.parameter Q y
      let η:=k/(1+Real.log P)
      300*η≤|y| → 1-η/16≤β → regularized deg Q ((β:ℂ)+I*y)≠0 := by
  obtain ⟨A,a1,pr⟩:=HBMTranslatedHeckePrincipalLandau.compare deg
  obtain ⟨k,kp,all⟩:=region deg a1
  refine ⟨k,kp,?_⟩
  intro Q β y P η high bl
  by_cases right : 1<β
  · have h : 1<((β:ℂ)+I*y).re := by simpa using right
    rw [agrees deg Q _ h]
    exact mul_ne_zero (sub_ne_zero.2 (fun e => by rw [e] at h;norm_num at h)) (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q.val 1) h).2
  have can : candidate A P Q 1 (regularized deg Q) y := by
    intro δ b dp ds dh bl bh bz
    let e:=Real.exp (error (Real.log (A*P))*(3*δ))
    have prb := (pr Q y δ dp ds).2 b bl bh bz
    have hz : HBMTranslatedHeckePrincipalLandau.size deg Q (1+δ) y ≤
        ((17/64)*e)*HBMTranslatedHeckePrincipalLandau.size deg Q (1+4*δ) y := prb.trans_eq (by ring)
    have raw:=HBMTranslatedHeckePrincipalPoleRatio.remove deg Q dp dh (show 0≤(17/64)*e by positivity) hz
    exact raw.trans_eq (by dsimp [e];ring)
  exact all Q 1 (one_pow 2) _ y P (HBMTranslatedHeckePrincipalLandau.parameter_pos _ _) (double Q y) can β high bl (le_of_not_gt right)

def conductor (q : ℕ) [NeZero q] (t : Fin (rank K)→ℝ) (y : ℝ) :=
  max (HBMTranslatedHeckePolynomialWidth.parameter q t y) (HBMTranslatedHeckePrincipalLandau.parameter (modulus (K:=K) q) y)

theorem small_real_character (deg : Module.finrank ℚ K=3) {cap : ℝ} (capPos : 0<cap) :
    ∃ k : ℝ,0<k ∧ k≤cap ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (_ : ν^2=1)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (β y : ℝ),
      let η:=k/(1+Real.log (conductor (K:=K) q t y))
      300*η≤|y| → 1-η/16≤β → global (modulus (K:=K) q).val ν ((β:ℂ)+I*y)≠0 := by
  obtain ⟨A,a1,cmp⟩:=HBMTranslatedHeckeLandauLift.compare deg
  obtain ⟨k,kp,small,all⟩:=small_region deg a1 capPos
  refine ⟨k,kp,small,?_⟩
  intro q inst ql χ cn t ν real r β y η high bl
  let Q:=modulus (K:=K) q
  let P:=conductor (K:=K) q t y
  have v1:=HBMTranslatedHeckePolynomialWidth.parameter_pos ql t y
  have h1 : HBMTranslatedHeckePolynomialWidth.parameter q t y≤P := le_max_left _ _
  have h2 : HBMTranslatedHeckePrincipalLandau.parameter Q y≤P := le_max_right _ _
  by_cases right : 1<β
  · have h : 1<((β:ℂ)+I*y).re := by simpa using right
    rw [euler deg Q.val ν _ h];exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q.val ν) h).2
  have can : candidate A P Q ν (global Q.val ν) y := by
    intro δ b dp ds dh bl bh bz
    have ob := (cmp q ql χ cn t ν r y δ dp ds).2 b bl bh bz
    have ex : Real.exp (error (Real.log (A*HBMTranslatedHeckePolynomialWidth.parameter q t y))*(3*δ))≤
        Real.exp (error (Real.log (A*P))*(3*δ)) := by
      apply Real.exp_le_exp.2;apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply HBMTranslatedHeckeLandauLift.log_error_mono
      exact Real.log_le_log (mul_pos (zero_lt_one.trans_le a1) (zero_lt_one.trans_le v1))
        (mul_le_mul_of_nonneg_left h1 (zero_le_one.trans a1))
    apply ob.trans
    apply mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left ex (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (by norm_num)
  exact all Q ν real _ y P (v1.trans h1) ((double Q y).trans (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    can β high bl (le_of_not_gt right)

theorem real_character (deg : Module.finrank ℚ K=3) :
    ∃ k : ℝ,0<k ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (_ : ν^2=1)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (β y : ℝ),
      let η:=k/(1+Real.log (conductor (K:=K) q t y))
      300*η≤|y| → 1-η/16≤β → global (modulus (K:=K) q).val ν ((β:ℂ)+I*y)≠0 := by
  obtain ⟨k,kp,_,all⟩:=small_real_character deg (cap:=1) zero_lt_one
  exact ⟨k,kp,all⟩

#print axioms principal
#print axioms real_character
end ThreeCubesResearch.HBMTranslatedHeckeRealHigh
