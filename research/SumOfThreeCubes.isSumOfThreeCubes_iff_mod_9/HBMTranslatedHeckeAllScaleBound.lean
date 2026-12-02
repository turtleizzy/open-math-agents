import HBMTranslatedHeckeAllClassUniform

/-! Below the modulus transition the elementary cubic ideal count
supplies the same O(qY²) majorant, uniformly at every positive scale.
The constants for each ideal class are independent of the character. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAllScaleBound
open NumberField NumberField.Units Finset HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeRadialUnfold
  HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeTentCutoff
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem trivial (deg : Module.finrank ℚ K=3) :
    ∃ C : ℝ,0≤C ∧ ∀ (J : NZ K) (a : NZ K→ℂ) (_ : ∀ I,‖a I‖≤1) (Y : ℝ),0<Y →
        ‖count J a Y‖≤C*Y^3 := by
  obtain ⟨A,ap,hA⟩ := counting K
  refine ⟨2*A*Real.exp 3,by positivity,?_⟩
  intro J a ua Y yp
  by_cases small : Y≤Real.exp (-1)
  · rw [at_zero J a yp small,norm_zero];positivity
  have cap : (cutoff (K:=K) Y:ℝ)≤2*(Real.exp 3*Y^3) := by
    have z : Real.exp ((Module.finrank ℚ K:ℝ)*(1+Real.log Y))=Real.exp 3*Y^3 := by
      rw [deg,mul_add,Real.exp_add]
      norm_num
      rw [show (3:ℝ)*Real.log Y=((3:ℕ):ℝ)*Real.log Y from rfl,Real.exp_nat_mul,Real.exp_log yp]
    have one : 1≤Real.exp ((Module.finrank ℚ K:ℝ)*(1+Real.log Y)) := by
      apply Real.one_le_exp_iff.2
      apply mul_nonneg (Nat.cast_nonneg _)
      have l := Real.log_le_log (Real.exp_pos _) (le_of_not_ge small)
      rw [Real.log_exp] at l;linarith
    have bound := Nat.ceil_lt_add_one (Real.exp_nonneg ((Module.finrank ℚ K:ℝ)*(1+Real.log Y)))
    rw [z] at bound one;unfold cutoff;rw [z];linarith
  have card : (ideals J Y).card≤(below K (cutoff (K:=K) Y)).card := by
    rw [ideals,Finset.card_subtype];exact Finset.card_filter_le _ _
  rw [count,HBMTranslatedHeckeRadialUnfold.restrict]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _∈ideals J Y,(1:ℝ) := by
      apply sum_le_sum;intro I _
      rw [weights,norm_mul,Complex.norm_real,Real.norm_eq_abs,radial,abs_of_nonneg (tent_bounded _).1]
      exact (mul_le_mul (ua _) (tent_bounded _).2 (tent_bounded _).1 zero_le_one).trans_eq (one_mul _)
    _ = ((ideals J Y).card:ℝ) := by simp
    _ ≤ _ := (show ((ideals J Y).card:ℝ)≤(below K (cutoff (K:=K) Y)).card by exact_mod_cast card).trans (hA _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left cap ap).trans_eq (by ring)

theorem all_scales (deg : Module.finrank ℚ K=3) :
    ∃ C : (J : NZ K)→(J.val ≃ₗ[ℤ]Vec)→ℝ,(∀ J e,0≤C J e) ∧
    ∀ (J : NZ K) (e : J.val ≃ₗ[ℤ]Vec) (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : ∀ i,0≤t i ∧ t i<1) (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),
      ∀ Y : ℝ,0<Y → ‖count J (idealValue (modulus (K:=K) q).val ν) Y‖≤C J e*q*Y^2 := by
  obtain ⟨B,bp,bb⟩ := trivial deg
  choose A hA using fun (J : NZ K) (e : J.val ≃ₗ[ℤ]Vec) =>
    HBMTranslatedHeckeAllClassUniform.per_class J e (deg ▸ (by decide : Odd 3))
  refine ⟨fun J e => max (A J e) B,fun J e => bp.trans (le_max_right _ _),?_⟩
  intro J e q inst ql χ nc t ν ht r Y yp
  by_cases qy : (q:ℝ)≤Y
  · exact ((hA J e).2 q ql χ nc t ν ht r Y qy).trans (by gcongr;exact le_max_left _ _)
  · have one (I : NZ K) : ‖idealValue (modulus (K:=K) q).val ν I‖≤1 := by
      unfold idealValue;split <;> simp [value_norm]
    apply (bb J _ one Y yp).trans
    rw [pow_succ Y 2]
    calc
      _ = B*Y*Y^2 := by ring
      _ ≤ _ := by gcongr;exact le_max_right _ _;exact le_of_not_ge qy

#print axioms all_scales
end ThreeCubesResearch.HBMTranslatedHeckeAllScaleBound
