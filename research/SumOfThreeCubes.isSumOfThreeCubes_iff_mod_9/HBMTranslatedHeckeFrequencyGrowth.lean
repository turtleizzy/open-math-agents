import HBMTranslatedHeckeJensenCount

/-! The vertical-strip bound with the full unbounded archimedean index,
uniform in simultaneous finite character, modulus and complex height. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFrequencyGrowth
open NumberField NumberField.Units Complex Finset HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeUniformClassSaving HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeStripGrowth
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeAllScaleBound HBMTranslatedHeckeClassContinuation
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K]

theorem frequencies_bound (t : Fin (rank K)→ℝ) (w : InfinitePlace K) :
    ‖frequencies K (-t) w‖₊≤(1+‖t‖₊)*cap w := by
  rw [frequencies,nnnorm_mul,cap,mul_left_comm (1+‖t‖₊),Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ ‖2*Real.pi‖₊ from bot_le)
  apply (nnnorm_sum_le _ _).trans
  apply sum_le_sum;intro i _
  rw [nnnorm_mul,Pi.neg_apply,nnnorm_neg]
  gcongr
  exact (show ‖t i‖₊≤‖t‖₊ from norm_le_pi_norm _ _).trans (le_add_self)

theorem uniform_class (J : NZ K) (e : J.val ≃ₗ[ℤ]Vec) (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,0≤A ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (Y : ℝ),0<Y →
      ‖count J (idealValue (modulus (K:=K) q).val ν) Y‖≤A*q*(1+‖t‖)*Y^2 := by
  obtain ⟨L,δ,D,dp,hd,b⟩ := HBMTranslatedHeckeAllClassSaving.saving e (deg ▸ (by decide : Odd 3))
  obtain ⟨T,tp,tr⟩ := trivial deg
  let G := L+(∑ w,cap w*size e w)/δ
  let A := 2*216*(G:ℝ)*D^2
  have ap : 0≤A := by dsimp [A];positivity
  refine ⟨max A T,le_trans ap (le_max_left _ _),?_⟩
  intro q inst ql χ nc t ν r Y yp
  by_cases qy : (q:ℝ)≤Y
  · let F : ℝ≥0 := 1+‖t‖₊
    have f1 : 1≤F := le_self_add
    have fr : L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ≤F*G := by
      have sc : (∑ w,‖frequencies K (-t) w‖₊*size e w)≤F*∑ w,cap w*size e w := by
        rw [Finset.mul_sum];apply sum_le_sum;intro w _
        rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (frequencies_bound t w) (by exact bot_le)
      dsimp only [G];rw [mul_add,←mul_div_assoc]
      exact add_le_add (le_mul_of_one_le_left (by exact bot_le) f1) (div_le_div_of_nonneg_right sc (by exact bot_le))
    have h := b q ql χ nc t ν r Y qy
    change ‖count J _ Y‖*(_/2:ℝ)≤_ at h
    have one : (1:ℝ)≤torsionOrder K := by exact_mod_cast Nat.pos_of_ne_zero (torsionOrder_ne_zero K)
    have rhs : 216*((L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*(D*Y)^2≤
        216*((F*G:ℝ≥0):ℝ)*q*(D*Y)^2 := by gcongr
    have realF : (F:ℝ)=1+‖t‖ := rfl
    rw [NNReal.coe_mul,realF] at rhs
    apply le_trans _ (show A*q*(1+‖t‖)*Y^2≤ max A T*q*(1+‖t‖)*Y^2 by gcongr;exact le_max_left _ _)
    dsimp only [A]
    nlinarith [mul_nonneg (norm_nonneg (count J (idealValue (modulus (K:=K) q).val ν) Y)) (sub_nonneg.2 one),h.trans rhs]
  · apply (tr J _ (unit _ ν) Y yp).trans
    calc
      T*Y^3 = T*Y*1*Y^2 := by ring
      _ ≤ _ := by gcongr;exact le_max_right _ _;exact le_of_not_ge qy;linarith [norm_nonneg t]

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ B : ℝ,1≤B ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (s : ℂ),
      3/4 ≤ s.re → s.re≤2 → ‖global (modulus (K:=K) q).val ν s‖≤B*q*(1+‖t‖)*‖s‖^2 := by
  let e (J : NZ K) := (basis deg J).some
  choose C hC using fun J : NZ K => uniform_class J (e J) deg
  let A (c : ClassGroup (𝓞 K)) := C (anchor c)*(144*Real.exp 4*(norm K (anchor c):ℝ)^2)
  refine ⟨max 1 (∑ c,A c),le_max_left _ _,?_⟩
  intro q inst ql χ nc t ν r s lo hi
  rw [global];apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c,A c*(q*(1+‖t‖)*‖s‖^2) := by
      apply sum_le_sum;intro c _
      have h := individual (anchor c) _ (mul_nonneg (mul_nonneg (hC _).1 (Nat.cast_nonneg q)) (by positivity))
        ((hC _).2 q ql χ nc t ν r) s lo hi
      apply h.trans_eq;dsimp [A];ring
    _ = (∑ c,A c)*(q*(1+‖t‖)*‖s‖^2) := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := by rw [mul_assoc (max 1 _),mul_assoc (max 1 _),mul_assoc (q:ℝ)];gcongr;exact le_max_right _ _

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeFrequencyGrowth
