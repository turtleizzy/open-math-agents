import HBMTranslatedHeckePrincipalTestEstimate
import HBMTranslatedHeckeNonquadraticPrimePNT
import HBMTranslatedHeckePerronRateConstants

/-! Uniform principal term and quantitative error for every shrinking ramp. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalTestPNT
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckePrincipalLandau
  HBMTranslatedHeckeTentInversion HBMTranslatedHeckePerronTail HBMTranslatedHeckePerronTest
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem log_parameter (Q : NZ K) {H : ℝ} (h1 : 1≤H) (level : (norm K Q:ℝ)≤Real.exp H) :
    1+Real.log (parameter Q (Real.exp H))≤12*H := by
  let T:=Real.exp H
  have tp : 0<T := Real.exp_pos _
  have t1 : 1≤T := Real.one_le_exp (zero_le_one.trans h1)
  have pp:=zero_lt_one.trans_le (parameter_pos Q T)
  have b : parameter Q T≤T*(4*T)^3 := by
    unfold parameter;rw [abs_of_pos tp]
    gcongr;linarith
  have l:=Real.log_le_log pp b
  rw [Real.log_mul tp.ne' (by positivity),Real.log_pow,Real.log_mul (by norm_num : (4:ℝ)≠0) tp.ne',
    show Real.log T=H by exact Real.log_exp H] at l
  have l4 : Real.log 4≤2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  change 1+Real.log (parameter Q T)≤12*H
  norm_num at l
  linarith

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧
    ∀ (Q : NZ K) (w : ℝ) (wp : 0<w) (w1 : w≤1) (H : ℝ),H₀≤H → (norm K Q:ℝ)≤Real.exp H →
      let X:=Real.exp (H^2)
      ‖primeSum (HBMTranslatedHeckeSharpWeight.test w wp w1) (imprimitive Q.val 1) X-((w*((1+w/2)*X-1):ℝ):ℂ)‖≤ B*Real.exp (H^2-c*H) := by
  obtain ⟨k,C,D,ε,kp,ks,cp,dp,ep,est⟩ := HBMTranslatedHeckePrincipalTestEstimate.estimate deg
  let c:=k/12
  have cc : 0<c := by dsimp [c];positivity
  let A:=144*C*cap*mass+576*C*Real.exp 1*cap+2*D*Real.exp 1*cap
  have cap0 : 0<cap := by unfold cap;positivity
  have m0 := mass_nonneg
  have ap : 0<A := by dsimp [A];positivity
  let H₀:=max 32 (2/ε)
  have base : (1:ℝ)≤H₀ := (by norm_num : (1:ℝ)≤32).trans (le_max_left _ _)
  refine ⟨A*(24/(c/2)^4),c/2,H₀,by positivity,by positivity,base,?_⟩
  intro Q w bpos b1 H large level;dsimp only
  have h1:=base.trans large
  have hp:=zero_lt_one.trans_le h1
  let X:=Real.exp (H^2)
  let T:=Real.exp H
  let δ:=1/H^2
  let W:=1+Real.log (parameter Q T)
  have wp : 1≤W := by dsimp [W];linarith [Real.log_nonneg (parameter_pos Q T)]
  have wh:=log_parameter Q h1 level
  have H32 : 32≤H := (le_max_left _ _).trans large
  have Hε : 2/ε≤H := (le_max_right _ _).trans large
  have h2 : H≤H^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.2 h1)]
  have ds : δ≤1/H := div_le_div_of_nonneg_left zero_le_one hp h2
  have de : δ<ε := ds.trans_lt (by apply (div_lt_iff₀ hp).2;have h:=(div_le_iff₀ ep).1 Hε;nlinarith)
  have d32 : δ≤1/32 := ds.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) H32)
  have h:=est Q w bpos b1 T δ X (Real.exp_pos _) (by dsimp [δ];positivity) de d32
    (Real.one_le_exp (sq_nonneg H))
  have fin:=HBMTranslatedHeckePerronRateConstants.rate cp dp kp ks h1 wp wh
  apply (h.trans fin).trans
  change A*H^4*X*Real.exp (-c*H)≤A*(24/(c/2)^4)*Real.exp (H^2-c/2*H)
  calc
    _ = (A*X)*(H^4*Real.exp (-c*H)) := by ring
    _ ≤ (A*X)*((24/(c/2)^4)*Real.exp (-(c/2)*H)) := mul_le_mul_of_nonneg_left (HBMTranslatedHeckeNonquadraticPrimePNT.absorb cc hp.le) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add];dsimp only [X];ring

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckePrincipalTestPNT
