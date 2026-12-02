import HBMTranslatedHeckeNearFactors
import HBMTranslatedHeckeContourDisk
import HBMTranslatedHeckeLandauPage

/-! In the small disk about one a real nonprincipal ideal character has
at most one zero, counted with its full multiplicity. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSingleExceptional
open NumberField NumberField.Units Complex Metric HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeLandauLift HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeLandauStep
  HBMTranslatedHeckeContourDisk HBMTranslatedHeckeEulerCenter HBMTranslatedHeckePrincipalComparison
  HBMTranslatedHeckeQuadraticEuler HBMTranslatedHeckeNearFactors HBMTranslatedHeckePolynomialWidth
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem monotone (Q : Ideal (𝓞 K)) (ν : Char K) (re : ν^2=1) {x y : ℝ} (xl : 1<x) (xy : x≤y) :
    principal Q y*size Q ν y 0≤principal Q x*size Q ν x 0 := by
  have h:=comparison Q ν ν re re xl xy
  have qq (z : ℝ) : quartet Q ν ν z=(principal Q z*size Q ν z 0)^2 := by
    unfold quartet size principal;rw [←pow_two,re];simp;ring
  rw [qq,qq] at h
  have x0 : 0≤principal Q x*size Q ν x 0 := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have y0 : 0≤principal Q y*size Q ν y 0 := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem at_most_one (deg : Module.finrank ℚ K=3) :
    ∃ k : ℝ,0<k ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : Char K) (_ : ν^2=1)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),
      let η:=k/(1+Real.log (parameter q t 0))
      nearCount (translated (modulus (K:=K) q).val ν 0) η ≤ 1 := by
  obtain ⟨A,a1,disk⟩:=data deg
  obtain ⟨ε,ep,pp⟩:=pole_strip K
  obtain ⟨k,kp,ck⟩:=HBMTranslatedHeckeLogWidthConstants.constants A ε a1 ep
  refine ⟨k,kp,?_⟩
  intro q inst ql χ cn t ν real r η
  let Q:=(modulus (K:=K) q).val
  let f:=translated Q ν 0
  let P:=parameter q t 0
  let D:=error (Real.log (8*A*P))
  obtain ⟨M,mp,af,fz,hb,vm,vu⟩:=disk q ql χ cn t ν r 0
  obtain ⟨yp,ys,ye,ee⟩:=ck P (parameter_pos ql t 0)
  change 0<η at yp
  change η≤1/32 at ys
  change 4*η<ε at ye
  change Real.exp (15*η*D)≤4/3 at ee
  have up : 1<1+η := by linarith
  have vp : 1<1+4*η := by linarith
  have free (z : ℂ) (_ : z∈HBMTranslatedHeckeLandauFactor.inner) (re : -(1/4)<z.re) : f z≠0 := by
    have h1 : 1<(center 0+z).re := by simp [HBMTranslatedHeckeEulerCenter.center];linarith
    dsimp only [f,translated];rw [euler deg _ _ _ h1];exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q ν) h1).2
  by_contra! no
  change 1<nearCount f η at no
  have nz:=two af fz mp hb free yp ys (by omega : 2≤nearCount f η)
  have ev (u : ℝ) (up : 0<u) : ‖f ((-(1/4)+u:ℝ):ℂ)‖=size Q ν (1+u) 0 := by
    have e : center 0+((-(1/4)+u:ℝ):ℂ)=((1+u:ℝ):ℂ)+I*0 := by push_cast [HBMTranslatedHeckeEulerCenter.center];ring
    dsimp only [f,translated];rw [e,euler deg _ _ _ (by simp;linarith)]
    simp [size]
  have leftv : ‖f (left η)‖=size Q ν (1+η) 0 := ev η yp
  have rightv : ‖f (right η)‖=size Q ν (1+4*η) 0 := ev (4*η) (by positivity)
  change ‖f (left η)‖≤(1/9)*(‖f (right η)‖*Real.exp (error (Real.log (M/‖f 0‖))*(3*η))) at nz
  rw [leftv,rightv] at nz
  have ap:=zero_lt_one.trans_le a1
  have p1:=parameter_pos ql t 0
  have D0 : 0≤D := by
    have l0:=Real.log_nonneg (show 1≤8*A*P by nlinarith [one_le_mul_of_one_le_of_one_le a1 p1])
    have l:=Real.log_pos (by norm_num : (1:ℝ)<4/3)
    have z:=Real.log_pos (by norm_num : (1:ℝ)<8)
    dsimp [D,error];positivity
  have vr : M/‖f 0‖≤8*A*P := by apply vu.trans;nlinarith [mul_pos ap (zero_lt_one.trans_le p1)]
  have le:=log_error_mono (Real.log_le_log vm vr)
  have expb : Real.exp (error (Real.log (M/‖f 0‖))*(3*η))≤4/3 := by
    apply (Real.exp_le_exp.2 _).trans ee
    exact (mul_le_mul_of_nonneg_right le (show 0≤3*η by positivity)).trans (by change D*(3*η)≤15*η*D;nlinarith [mul_nonneg yp.le D0])
  have hL : size Q ν (1+η) 0≤(1/9)*(size Q ν (1+4*η) 0*(4/3)) :=
    nz.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left expb (norm_nonneg _)) (by norm_num))
  have hU : principal Q (1+η)≤5*principal Q (1+4*η) := by
    have e:=pp Q (1+η) (1+4*η) up (by linarith) (by linarith)
    rw [add_sub_cancel_left,add_sub_cancel_left,show 4*η/η=4 by field_simp] at e
    norm_num at e;exact (div_le_iff₀ (positive Q vp)).1 e
  have low:=monotone Q ν real up (show 1+η≤1+4*η by linarith)
  have prod:=mul_le_mul hU hL (norm_nonneg _) (show 0≤5*principal Q (1+4*η) by have:=positive Q vp;positivity)
  have pos:=mul_pos (positive Q vp) (HBMTranslatedHeckeLogWidth.size_pos Q ν vp 0)
  nlinarith [low.trans prod]

#print axioms at_most_one
end ThreeCubesResearch.HBMTranslatedHeckeSingleExceptional
