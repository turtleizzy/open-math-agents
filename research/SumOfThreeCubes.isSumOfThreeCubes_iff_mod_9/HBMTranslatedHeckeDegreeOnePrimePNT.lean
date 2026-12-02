import HBMTranslatedHeckeTentDegreeOne

/-! A de la Vallée Poussin bound for the actual degree-one prime ideals
after removal of all composite rational norms and higher powers. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeDegreeOnePrimePNT
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeTentPrimeSum
  HBMTranslatedHeckeTentDegreeOne
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def loss := 3*(Real.exp 1+1)*(4+Real.log (Real.exp 1+1))

theorem composite_bound {H : ℝ} (h1 : 1≤H) :
    let X:=Real.exp (H^2)
    let N:=cutoff X
    (N.sqrt:ℝ)*3*Real.log N ≤ loss*Real.exp (H^2-(1/4)*H) := by
  intro X N
  let A:=Real.exp 1+1
  have a1 : 1≤A := by dsimp [A];linarith [Real.exp_pos 1]
  have ap := zero_lt_one.trans_le a1
  have hp := zero_lt_one.trans_le h1
  have xp : 0<X := Real.exp_pos _
  have x1 : 1≤X := Real.one_le_exp (sq_nonneg H)
  have npos : 0<N := Nat.ceil_pos.2 (mul_pos (Real.exp_pos _) xp)
  have n1 : (1:ℝ)≤N := by exact_mod_cast npos
  have ceil := Nat.ceil_lt_add_one (mul_nonneg (Real.exp_pos 1).le xp.le)
  have nu : (N:ℝ)≤A*X := by
    change (⌈Real.exp 1*X⌉₊:ℝ)≤(Real.exp 1+1)*X
    linarith
  let S:=Real.exp (H^2/2)
  have sp : 0<S := Real.exp_pos _
  have sq : S^2=X := by rw [pow_two,←Real.exp_add,show H^2/2+H^2/2=H^2 by ring]
  have ns : (N.sqrt:ℝ)^2≤(N:ℝ) := by exact_mod_cast Nat.sqrt_le' N
  have su : (N.sqrt:ℝ)≤A*S := by
    have m : A*X≤(A*S)^2 := by rw [mul_pow,sq];nlinarith [mul_nonneg (mul_nonneg ap.le (sub_nonneg.2 a1)) xp.le]
    nlinarith [ns.trans (nu.trans m),(Nat.cast_nonneg N.sqrt : 0≤(N.sqrt:ℝ)),mul_pos ap sp]
  have ln := Real.log_le_log (zero_lt_one.trans_le n1) nu
  rw [Real.log_mul ap.ne' xp.ne',show Real.log X=H^2 from Real.log_exp _] at ln
  let E:=Real.exp (H^2/4)
  have e1 : 1≤E := Real.one_le_exp (by positivity)
  have hl : Real.log N≤(4+Real.log A)*E := by
    have e:=Real.add_one_le_exp (H^2/4)
    dsimp only [E];nlinarith [mul_nonneg (Real.log_nonneg a1) (sub_nonneg.2 e1)]
  have ee : S*E≤Real.exp (H^2-(1/4)*H) := by
    dsimp [S,E];rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 h1)]
  have l0 : 0≤3*A*(4+Real.log A) := by have:=Real.log_nonneg a1;positivity
  calc
    _ ≤ A*S*3*((4+Real.log A)*E) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right su (by norm_num)) hl (Real.log_nonneg n1) (by positivity)
    _ = (3*A*(4+Real.log A))*(S*E) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ee l0

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ^2≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (H : ℝ),H₀≤H → (q:ℝ)*(1+‖t‖)≤Real.exp H →
      ‖degreeOne (imprimitive (modulus (K:=K) q).val ν) (Real.exp (H^2))‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,bp,cp,h1,all⟩ := HBMTranslatedHeckeNonquadraticPrimePNT.uniform deg
  have loss0 : 0≤loss := by
    have a : 1≤Real.exp 1+1 := by linarith [Real.exp_pos 1]
    unfold loss;have:=Real.log_nonneg a;positivity
  let d:=min c (1/4)
  refine ⟨B+loss,d,H₀,by linarith,lt_min cp (by norm_num),h1,?_⟩
  intro q inst ql χ nq t ν r H hh level
  let a:=imprimitive (modulus (K:=K) q).val ν
  let X:=Real.exp (H^2)
  have u := all q ql χ nq t ν r H hh level
  have b := transfer a (omitted_norm _ ν) (show 0<X from Real.exp_pos _)
  rw [deg] at b
  have tr:=b.trans (by simpa only [Nat.cast_ofNat] using composite_bound (h1.trans hh))
  have hp := (zero_le_one.trans h1).trans hh
  have ec : Real.exp (H^2-c*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_left c (1/4:ℝ)) hp]
  have ed : Real.exp (H^2-1/4*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_right c (1/4:ℝ)) hp]
  change ‖degreeOne a X‖≤_
  have eq : degreeOne a X=primeSum a X-(primeSum a X-degreeOne a X) := by ring
  calc
    _ ≤ ‖primeSum a X‖+‖primeSum a X-degreeOne a X‖ := by nth_rw 1 [eq];exact norm_sub_le _ _
    _ ≤ B*Real.exp (H^2-d*H)+loss*Real.exp (H^2-d*H) := add_le_add (u.trans (mul_le_mul_of_nonneg_left ec bp.le))
      (tr.trans (mul_le_mul_of_nonneg_left ed loss0))
    _ = _ := by ring

#print axioms composite_bound
#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeDegreeOnePrimePNT
