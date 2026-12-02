import HBMTranslatedHeckePrincipalSharpPNT
import HBMTranslatedHeckeSharpDegreeOne
import HBMTranslatedHeckeDegreeOnePrimePNT

/-! Quantitative prime ideal theorem for degree-one primes of a cubic number field. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalSharpDegreeOne
open Finset NumberField NumberField.Units HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeVonMangoldt
  HBMTranslatedHeckeTentDegreeOne HBMTranslatedHeckeSharpTransfer HBMTranslatedHeckeEuler
  HBMTranslatedHeckeDegreeOnePrimePNT HBMTranslatedHeckeSharpDegreeOne
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧ ∀ (Q : NZ K) (H : ℝ),H₀≤H → (norm K Q:ℝ)≤Real.exp H →
      let X:=Real.exp (H^2)
      ‖prime (imprimitive Q.val 1) X-(X:ℂ)‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,bp,cp,h1,all⟩ := HBMTranslatedHeckePrincipalSharpPNT.uniform deg
  have loss0 : 0≤loss := by
    have a : 1≤Real.exp 1+1 := by linarith [Real.exp_pos 1]
    unfold loss;have:=Real.log_nonneg a;positivity
  let d:=min c (1/4)
  refine ⟨B+loss,d,H₀,by linarith,lt_min cp (by norm_num),h1,?_⟩
  intro Q H hh level;dsimp only
  let a:=imprimitive Q.val 1
  let X:=Real.exp (H^2)
  have u := all Q H hh level
  have b := HBMTranslatedHeckeSharpDegreeOne.transfer a (omitted_norm _ 1) (show 0<X from Real.exp_pos _)
  rw [deg] at b
  have tr:=b.trans (by simpa only [Nat.cast_ofNat] using composite_bound (h1.trans hh))
  have hp := (zero_le_one.trans h1).trans hh
  have ec : Real.exp (H^2-c*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_left c (1/4:ℝ)) hp]
  have ed : Real.exp (H^2-1/4*H)≤Real.exp (H^2-d*H) := by
    rw [Real.exp_le_exp];linarith [mul_le_mul_of_nonneg_right (min_le_right c (1/4:ℝ)) hp]
  change ‖prime a X-(X:ℂ)‖≤_
  have eq : prime a X-(X:ℂ)=(sharp a X-(X:ℂ))-(sharp a X-prime a X) := by ring
  calc
    _ ≤ ‖sharp a X-(X:ℂ)‖+‖sharp a X-prime a X‖ := by nth_rw 1 [eq];exact norm_sub_le _ _
    _ ≤ B*Real.exp (H^2-d*H)+loss*Real.exp (H^2-d*H) := add_le_add (u.trans (mul_le_mul_of_nonneg_left ec bp.le))
      (tr.trans (mul_le_mul_of_nonneg_left ed loss0))
    _ = _ := by ring

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckePrincipalSharpDegreeOne
