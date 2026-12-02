import HBMTranslatedHeckePrincipalOmittedContinuation
import HBMTranslatedHeckeLandauLift

/-! Uniform Landau disk comparison for the pole-cleared principal
Euler products, with the ideal conductor included in the parameter. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalLandau
open NumberField Complex Metric HBMTranslatedIdealCounting HBMTranslatedHeckeEulerCenter
  HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeLandauStep
  HBMTranslatedHeckePrincipalOmittedContinuation HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckePositivity
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def parameter (Q : NZ K) (y : ℝ) := (norm K Q:ℝ)*(3+|y|)^3
def size (deg : Module.finrank ℚ K=3) (Q : NZ K) (x y : ℝ) := ‖regularized deg Q ((x:ℂ)+I*y)‖

theorem parameter_pos (Q : NZ K) (y : ℝ) : 1≤parameter Q y := by
  apply one_le_mul_of_one_le_of_one_le (show (1:ℝ)≤norm K Q by exact_mod_cast positive Q)
  exact one_le_pow₀ (by linarith [abs_nonneg y])

theorem disk (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ (Q : NZ K) (y : ℝ),
      let f:=fun z : ℂ => regularized deg Q (center y+z)
      ∃ M : ℝ,1≤M ∧ AnalyticOnNhd ℂ f HBMTranslatedHeckeLandauFactor.outer ∧ f 0≠0 ∧
        (∀ z∈HBMTranslatedHeckeLandauFactor.outer,‖f z‖≤M) ∧
        (∀ z∈HBMTranslatedHeckeLandauFactor.inner,-(1/4)<z.re → f z≠0) ∧
        0<M/‖f 0‖ ∧ M/‖f 0‖≤A*parameter Q y := by
  obtain ⟨B,b1,unif⟩:=HBMTranslatedHeckePrincipalOmittedContinuation.polynomial deg
  let Z:=zetaCap K
  have z1 : 1≤Z := le_max_left _ _
  have zp:=zero_lt_one.trans_le z1
  refine ⟨B*(4*Z),one_le_mul_of_one_le_of_one_le b1 (by linarith),?_⟩
  intro Q y f
  let P:=parameter Q y
  let M:=B*P
  have p1:=parameter_pos Q y
  have m1 : 1≤M := one_le_mul_of_one_le_of_one_le b1 p1
  have hc : 1<(center y).re := by norm_num [HBMTranslatedHeckeEulerCenter.center]
  have hcenter (z : ℂ) (hz : z∈HBMTranslatedHeckeLandauFactor.outer) : center y+z∈closedBall (center y) (1/2:ℝ) := by
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using (mem_closedBall_zero_iff.1 hz)
  have strip (z : ℂ) (hz : z∈HBMTranslatedHeckeLandauFactor.outer) := HBMTranslatedHeckeJensenCount.strip y _ (hcenter z hz)
  have hd : DifferentiableOn ℂ (regularized deg Q) {s : ℂ | 2/3<s.re} := fun s h =>
    (regular_at deg Q s h).differentiableWithinAt
  have af : AnalyticOnNhd ℂ f HBMTranslatedHeckeLandauFactor.outer := by
    intro z hz
    apply (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ (by
      change 2/3<(center y+z).re;linarith [(strip z hz).1])).comp
    fun_prop
  have hb (z : ℂ) (hz : z∈HBMTranslatedHeckeLandauFactor.outer) : ‖f z‖≤M := by
    obtain ⟨l,u,g⟩:=strip z hz
    apply (unif Q _ l u).trans
    dsimp only [M,P,parameter];rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) (by positivity)
  have free (z : ℂ) (_ : z∈HBMTranslatedHeckeLandauFactor.inner) (re : -(1/4)<z.re) : f z≠0 := by
    have h1 : 1<(center y+z).re := by simp [HBMTranslatedHeckeEulerCenter.center];linarith
    dsimp only [f];rw [agrees deg Q _ h1]
    exact mul_ne_zero (sub_ne_zero.2 (fun e => by rw [e] at h1;norm_num at h1))
      (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q.val 1) h1).2
  have z4 : 1/4≤‖center y-1‖ := by
    have w:=Complex.abs_re_le_norm (center y-1)
    norm_num [HBMTranslatedHeckeEulerCenter.center] at w
    exact w
  have b : Z⁻¹≤‖productValue (imprimitive Q.val 1) (center y)‖ := by
    have v:=lower deg Q.val 1 y;rw [euler deg Q.val 1 (center y) hc] at v;exact v
  have low : (4*Z)⁻¹≤‖f 0‖ := by
    dsimp only [f];rw [add_zero,agrees deg Q _ hc,norm_mul]
    calc
      _ = (1/4)*Z⁻¹ := by ring
      _ ≤ _ := mul_le_mul z4 b (inv_nonneg.2 zp.le) (norm_nonneg _)
  have fpos : 0<‖f 0‖ := (inv_pos.2 (by positivity)).trans_le low
  have rat : M/‖f 0‖≤B*(4*Z)*P := by
    apply (div_le_iff₀ fpos).2
    have l : 1≤(4*Z)*‖f 0‖ := by rw [←one_div,div_le_iff₀ (by positivity : 0<4*Z),mul_comm] at low;exact low
    calc
      _ ≤ M*((4*Z)*‖f 0‖) := le_mul_of_one_le_right (zero_le_one.trans m1) l
      _ = _ := by dsimp [M];ring
  exact ⟨M,m1,af,norm_pos_iff.1 fpos,hb,free,div_pos (zero_lt_one.trans_le m1) fpos,rat⟩

theorem compare (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ (Q : NZ K) (y η : ℝ),0<η → η≤1/32 →
      let R:=size deg Q (1+4*η) y*Real.exp (error (Real.log (A*parameter Q y))*(3*η))
      size deg Q (1+η) y≤R ∧ ∀ β : ℝ,1-η/16≤β → β≤1 → regularized deg Q ((β:ℂ)+I*y)=0 →
        size deg Q (1+η) y≤(17/64)*R := by
  obtain ⟨A,a1,ds⟩:=disk deg
  refine ⟨A,a1,?_⟩
  intro Q y η ep es
  let P:=parameter Q y
  let f (z : ℂ):=regularized deg Q (center y+z)
  obtain ⟨M,m1,af,fn,hb,free,vm,rat⟩:=ds Q y
  have h:=HBMTranslatedHeckeLandauStep.compare af fn m1 hb free ep es
  have ev (u : ℝ) : ‖f ((-(1/4)+u:ℝ):ℂ)‖=size deg Q (1+u) y := by
    have e : center y+((-(1/4)+u:ℝ):ℂ)=((1+u:ℝ):ℂ)+I*y := by push_cast [HBMTranslatedHeckeEulerCenter.center];ring
    dsimp only [f];rw [e];rfl
  have e1 : ‖f (left η)‖=size deg Q (1+η) y := ev _
  have e2 : ‖f (right η)‖=size deg Q (1+4*η) y := ev _
  have large : ‖f (right η)‖*Real.exp (error (Real.log (M/‖f 0‖))*(3*η))≤
      size deg Q (1+4*η) y*Real.exp (error (Real.log (A*P))*(3*η)) := by
    rw [e2];apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.2;apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact HBMTranslatedHeckeLandauLift.log_error_mono (Real.log_le_log vm rat)
  refine ⟨e1 ▸ h.1.trans large,?_⟩
  intro β bl bh bz
  have fb : f ((β-5/4:ℝ):ℂ)=0 := by
    have e : center y+((β-5/4:ℝ):ℂ)=(β:ℂ)+I*y := by push_cast [HBMTranslatedHeckeEulerCenter.center];ring
    dsimp only [f];rw [e,bz]
  rw [←e1]
  exact (h.2 (β-5/4) (by linarith) (by linarith) fb).trans (mul_le_mul_of_nonneg_left large (by norm_num))

#print axioms compare
end ThreeCubesResearch.HBMTranslatedHeckePrincipalLandau
