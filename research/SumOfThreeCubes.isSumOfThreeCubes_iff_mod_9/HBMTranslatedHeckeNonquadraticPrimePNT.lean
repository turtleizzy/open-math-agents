import HBMTranslatedHeckePerronEstimate
import HBMTranslatedHeckePerronRateConstants

/-! A uniform prime-ideal-power theorem with a de la Vallée Poussin
error, for the fixed logarithmic tent. The finite character is
nonquadratic and all compatible archimedean and ordinary-class twists
are included. The height parameter H is the square root of log X. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeNonquadraticPrimePNT
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePolynomialWidth
  HBMTranslatedHeckeTentInversion HBMTranslatedHeckePerronTail HBMTranslatedHeckeTentPrimeSum
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem absorb {c H : ℝ} (cp : 0<c) (hp : 0≤H) :
    H^4*Real.exp (-c*H)≤(24/(c/2)^4)*Real.exp (-(c/2)*H) := by
  have b:=Real.pow_div_factorial_le_exp (c/2*H) (mul_nonneg (show 0≤c/2 by positivity) hp) 4
  norm_num [Nat.factorial] at b
  have hl : H^4≤(24/(c/2)^4)*Real.exp ((c/2)*H) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [b]
  apply (mul_le_mul_of_nonneg_right hl (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,←Real.exp_add,show c/2*H+-c*H= -(c/2)*H by ring]

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧
    ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ^2≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (H : ℝ),H₀≤H → (q:ℝ)*(1+‖t‖)≤Real.exp H →
      ‖primeSum (imprimitive (modulus (K:=K) q).val ν) (Real.exp (H^2))‖≤ B*Real.exp (H^2-c*H) := by
  obtain ⟨k,C,D,ε,kp,ks,cp,dp,ep,est⟩ := HBMTranslatedHeckePerronEstimate.estimate deg
  let c:=k/12
  have cc : 0<c := by dsimp [c];positivity
  let A:=144*C*cap*mass+576*C*Real.exp 1*cap+2*D*Real.exp 1*cap
  have cap0 : 0<cap := by unfold cap;positivity
  have m0 := mass_nonneg
  have ap : 0<A := by dsimp [A];positivity
  let H₀:=max 32 (2/ε)
  have base : (1:ℝ)≤H₀ := (by norm_num : (1:ℝ)≤32).trans (le_max_left _ _)
  refine ⟨A*(24/(c/2)^4),c/2,H₀,by positivity,by positivity,base,?_⟩
  intro q inst ql χ nq t ν r H large level
  have h1:=base.trans large
  have hp:=zero_lt_one.trans_le h1
  let X:=Real.exp (H^2)
  let T:=Real.exp H
  let δ:=1/H^2
  let W:=1+Real.log (parameter q t T)
  have wp : 1≤W := by dsimp [W];linarith [Real.log_nonneg (parameter_pos ql t T)]
  have wh:=HBMTranslatedHeckePerronRateConstants.log_parameter q t h1 level ql
  have H32 : 32≤H := (le_max_left _ _).trans large
  have Hε : 2/ε≤H := (le_max_right _ _).trans large
  have h2 : H≤H^2 := by nlinarith [mul_nonneg hp.le (sub_nonneg.2 h1)]
  have ds : δ≤1/H := div_le_div_of_nonneg_left zero_le_one hp h2
  have de : δ<ε := ds.trans_lt (by apply (div_lt_iff₀ hp).2;have h:=(div_le_iff₀ ep).1 Hε;nlinarith)
  have d32 : δ≤1/32 := ds.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) H32)
  have h:=est q ql χ nq t ν r T δ X (Real.exp_pos _) (by dsimp [δ];positivity) de d32
    (Real.one_le_exp (sq_nonneg H))
  have fin:=HBMTranslatedHeckePerronRateConstants.rate cp dp kp ks h1 wp wh
  apply (h.trans fin).trans
  change A*H^4*X*Real.exp (-c*H)≤A*(24/(c/2)^4)*Real.exp (H^2-c/2*H)
  calc
    _ = (A*X)*(H^4*Real.exp (-c*H)) := by ring
    _ ≤ (A*X)*((24/(c/2)^4)*Real.exp (-(c/2)*H)) := mul_le_mul_of_nonneg_left (absorb cc hp.le) (by positivity)
    _ = _ := by rw [sub_eq_add_neg,Real.exp_add];dsimp only [X];ring

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeNonquadraticPrimePNT
