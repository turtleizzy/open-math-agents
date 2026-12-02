import HBMTranslatedHeckeSharpDegreeOne
import HBMTranslatedHeckeFullSharpPNT
import HBMTranslatedHeckeDegreeOnePrimePNT

/-! Uniform prime estimates for genuine ideal harmonics with nonprincipal square. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullSharpDegreeOne
open HBMTranslatedHeckeSharpDegreeOne Finset NumberField NumberField.Units HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeVonMangoldt
  HBMTranslatedHeckeTentDegreeOne HBMTranslatedHeckeSharpTransfer HBMTranslatedHeckeEuler
  HBMTranslatedHeckeDegreeOnePrimePNT
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (_ : imprimitive (modulus (K:=K) q).val (ν^2)≠imprimitive (modulus (K:=K) q).val 1)
      (H : ℝ),H₀≤H → (q:ℝ)*(1+‖t‖)≤Real.exp H →
      ‖prime (imprimitive (modulus (K:=K) q).val ν) (Real.exp (H^2))‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,bp,cp,h1,all⟩ := HBMTranslatedHeckeFullSharpPNT.uniform deg
  have loss0 : 0≤loss := by
    have a : 1≤Real.exp 1+1 := by linarith [Real.exp_pos 1]
    unfold loss;have:=Real.log_nonneg a;positivity
  let d:=min c (1/4)
  refine ⟨B+loss,d,H₀,by linarith,lt_min cp (by norm_num),h1,?_⟩
  intro q inst ql χ t ν r nq H hh level
  let a:=imprimitive (modulus (K:=K) q).val ν
  let X:=Real.exp (H^2)
  have u := all q ql χ t ν r nq H hh level
  have b := HBMTranslatedHeckeSharpDegreeOne.transfer a (omitted_norm _ ν) (show 0<X from Real.exp_pos _)
  rw [deg] at b
  have tr:=b.trans (by simpa only [Nat.cast_ofNat] using composite_bound (h1.trans hh))
  have hp := (zero_le_one.trans h1).trans hh
  have ec : Real.exp (H^2-c*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_left c (1/4:ℝ)) hp]
  have ed : Real.exp (H^2-1/4*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_right c (1/4:ℝ)) hp]
  change ‖prime a X‖≤_
  have eq : prime a X=sharp a X-(sharp a X-prime a X) := by ring
  calc
    _ ≤ ‖sharp a X‖+‖sharp a X-prime a X‖ := by nth_rw 1 [eq];exact norm_sub_le _ _
    _ ≤ B*Real.exp (H^2-d*H)+loss*Real.exp (H^2-d*H) := add_le_add (u.trans (mul_le_mul_of_nonneg_left ec bp.le))
      (tr.trans (mul_le_mul_of_nonneg_left ed loss0))
    _ = _ := by ring

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeFullSharpDegreeOne
