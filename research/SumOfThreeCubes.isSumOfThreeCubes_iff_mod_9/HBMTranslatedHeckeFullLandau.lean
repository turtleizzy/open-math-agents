import HBMTranslatedHeckeLandauLift
import HBMTranslatedHeckeFullHarmonicContinuation
import HBMTranslatedHeckeLandauStep
import HBMTranslatedHeckeEffectiveWidth

/-! The two-point Landau comparison for the actual Euler product of each
compatible integral, real and ordinary-class harmonic. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullLandau
open NumberField NumberField.Units Complex Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift HBMTranslatedHeckePositivity
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeEulerCenter HBMTranslatedHeckePolynomialWidth HBMTranslatedHeckeLandauFactor
  HBMTranslatedHeckeLandauLift HBMTranslatedHeckeFullHarmonicContinuation
  HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeLandauStep
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem compare (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (_ : imprimitive (modulus (K:=K) q).val ν≠imprimitive (modulus (K:=K) q).val 1)
      (y η : ℝ),0<η → η≤1/32 →
      let Q := (modulus (K:=K) q).val
      let R := size Q ν (1+4*η) y*Real.exp (error (Real.log (A*parameter q t y))*(3*η))
      size Q ν (1+η) y≤R ∧
        ∀ β : ℝ,1-η/16≤β → β≤1 → continued Q ν ((β:ℂ)+I*y)=0 →
          size Q ν (1+η) y≤(17/64)*R := by
  obtain ⟨B,bp,unif⟩ := HBMTranslatedHeckeFullHarmonicContinuation.polynomial deg
  have z1 : 1≤zetaCap K := le_max_left _ _
  have zp : 0<zetaCap K := zero_lt_one.trans_le z1
  refine ⟨B*zetaCap K,one_le_mul_of_one_le_of_one_le bp z1,?_⟩
  intro q inst ql χ t ν r nc y η ep es
  let Q := (modulus (K:=K) q).val
  let f (z : ℂ) := continued Q ν (center y+z)
  let P := parameter q t y
  let M := B*P
  have P1 : 1≤P := parameter_pos ql t y
  have m1 : 1≤M := one_le_mul_of_one_le_of_one_le bp P1
  have hcenter (z : ℂ) (hz : z∈outer) : center y+z∈closedBall (center y) (1/2:ℝ) := by
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using (mem_closedBall_zero_iff.1 hz)
  have hstrip (z : ℂ) (hz : z∈outer) := HBMTranslatedHeckeJensenCount.strip y _ (hcenter z hz)
  have hd : DifferentiableOn ℂ (continued Q ν) {w : ℂ | 2/3<w.re} := fun w hw =>
    (HBMTranslatedHeckeFullHarmonicContinuation.holomorphic deg q ql χ t ν r nc w hw).differentiableWithinAt
  have af : AnalyticOnNhd ℂ f outer := by
    intro z hz
    apply (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ (by
      change 2/3<(center y+z).re;linarith [(hstrip z hz).1])).comp
    fun_prop
  have low : (zetaCap K)⁻¹≤‖f 0‖ := by
    have rc : 1<(center y).re := by norm_num [HBMTranslatedHeckeEulerCenter.center]
    have base:=lower deg Q ν y
    rw [HBMTranslatedHeckeGlobalContinuation.euler deg Q ν _ rc] at base
    simpa only [f,add_zero,agrees deg Q ν _ rc] using base
  have fpos : 0<‖f 0‖ := (inv_pos.2 zp).trans_le low
  have ratio : M/‖f 0‖≤B*zetaCap K*P := by
    apply (div_le_iff₀ fpos).2
    have prod : 1≤zetaCap K*‖f 0‖ := by rw [←one_div,div_le_iff₀ zp,mul_comm] at low;exact low
    calc
      M ≤ M*(zetaCap K*‖f 0‖) := le_mul_of_one_le_right (zero_le_one.trans m1) prod
      _ = _ := by dsimp [M];ring
  have bounds (z : ℂ) (hz : z∈outer) : ‖f z‖≤M := by
    obtain ⟨l,u,d⟩ := hstrip z hz
    apply (unif q ql χ t ν r nc _ l u).trans
    calc
      _ ≤ B*q*(1+‖t‖)*(2+|y|)^2 := by gcongr
      _ = _ := by dsimp [M,P,parameter];ring
  have free (z : ℂ) (_ : z∈HBMTranslatedHeckeLandauFactor.inner) (re : -(1/4)<z.re) : f z≠0 := by
    have h1 : 1<(center y+z).re := by simp [HBMTranslatedHeckeEulerCenter.center];linarith
    dsimp only [f]
    rw [agrees deg _ _ _ h1]
    exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q ν) h1).2
  have h := HBMTranslatedHeckeLandauStep.compare af (norm_pos_iff.1 fpos) m1 bounds free ep es
  have ev (u : ℝ) (up : 0<u) : ‖f ((-(1/4)+u:ℝ):ℂ)‖=size Q ν (1+u) y := by
    have e : center y+((-(1/4)+u:ℝ):ℂ)=((1+u:ℝ):ℂ)+I*y := by push_cast [HBMTranslatedHeckeEulerCenter.center];ring
    dsimp only [f]
    rw [e,agrees deg _ _ _ (by simp;linarith)];rfl
  have e1 : ‖f (left η)‖=size Q ν (1+η) y := ev η ep
  have e2 : ‖f (right η)‖=size Q ν (1+4*η) y := ev (4*η) (by positivity)
  have large : ‖f (right η)‖*Real.exp (error (Real.log (M/‖f 0‖))*(3*η))≤
      size Q ν (1+4*η) y*Real.exp (error (Real.log (B*zetaCap K*P))*(3*η)) := by
    rw [e2];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.2
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact log_error_mono (Real.log_le_log (div_pos (zero_lt_one.trans_le m1) fpos) ratio)
  refine ⟨e1 ▸ h.1.trans large,?_⟩
  intro β bl bh bz
  have fb : f ((β-5/4:ℝ):ℂ)=0 := by
    have e : center y+((β-5/4:ℝ):ℂ)=(β:ℂ)+I*y := by push_cast [HBMTranslatedHeckeEulerCenter.center];ring
    dsimp only [f]
    rwa [e]
  rw [←e1]
  apply (h.2 (β-5/4) (by linarith) (by linarith) fb).trans
  exact mul_le_mul_of_nonneg_left large (by norm_num)

#print axioms compare
end ThreeCubesResearch.HBMTranslatedHeckeFullLandau
