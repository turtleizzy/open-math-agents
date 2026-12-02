import HBMTranslatedHeckeGlobalContinuation

/-! Continuation also holds for any given lift satisfying the stated
positive-generator identity. This allows compatibility with tensor powers
and integral-frequency twists without normalizing them independently. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeArbitraryLift
open NumberField NumberField.Units Complex Finset HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeClassContinuation HBMTranslatedHeckeRadialContinuity
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K]

theorem holomorphic (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nc : χ≠1)
    (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (r : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
    (s : ℂ) (hs : 2/3<s.re) : DifferentiableAt ℂ (global (modulus (K:=K) q).val ν) s := by
  apply DifferentiableAt.fun_sum
  intro c _
  let J := anchor c
  let e := (basis deg J).some
  obtain ⟨L,δ,D,_,_,b⟩ := HBMTranslatedHeckeAllClassSaving.saving e (deg ▸ (by decide : Odd 3))
  let C : ℝ := 2*216*((L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*D^2
  have bound (Y : ℝ) (qy : (q:ℝ)≤Y) :
      ‖count J (idealValue (modulus (K:=K) q).val ν) Y‖≤C*Y^2 := by
    have h := b q ql χ nc t ν r Y qy
    change ‖count J _ Y‖*(_/2:ℝ)≤_ at h
    have one : (1:ℝ)≤torsionOrder K := by exact_mod_cast Nat.pos_of_ne_zero (torsionOrder_ne_zero K)
    dsimp only [C]
    nlinarith [mul_nonneg (norm_nonneg (count J (idealValue (modulus (K:=K) q).val ν) Y)) (sub_nonneg.2 one)]
  exact HBMTranslatedHeckeClassContinuation.holomorphic J _ s hs (HBMTranslatedHeckeMellinRegularity.cubic J _ bound hs)

theorem arch_square (t : Fin (rank K)→ℝ) (x : Kˣ) : arch K (fun i => 2*t i) x=(arch K t x)^2 := by
  apply Multiplicative.toAdd.injective
  change (((∑ i,(2*t i)*coord K x i):ℝ):AddCircle (1:ℝ))=2 • (((∑ i,t i*coord K x i):ℝ):AddCircle (1:ℝ))
  simp only [two_mul,add_mul,Finset.sum_add_distrib,two_nsmul,QuotientAddGroup.mk_add]

theorem square (Q : NZ K) (χ : MulChar ((𝓞 K)⧸Q.val) ℂ)
    (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (r : HBMTranslatedHeckePositiveLift.Realizes Q χ t ν) :
    HBMTranslatedHeckePositiveLift.Realizes Q (χ^2) (fun i => 2*t i) (ν^2) := by
  intro J α ca
  obtain ⟨c,hc,eq⟩ := r J α ca
  refine ⟨c^2,by rw [norm_pow,hc,one_pow],?_⟩
  intro x xp
  have h := congrArg (·^2) (eq x xp)
  have pow (z : Phase) : HBMTranslatedHeckeEvenLift.value (z^2)=(HBMTranslatedHeckeEvenLift.value z)^2 := by rw [pow_two,value_mul,pow_two]
  have iv (I : NZ K) : idealValue Q.val (ν^2) I=(idealValue Q.val ν I)^2 := by
    by_cases gc : I.val⊔Q.val=⊤ <;> simp [idealValue,gc,MonoidHom.pow_apply,pow]
  rw [arch_square,pow,iv,←mul_pow,←h,div_pow]
  simp only [pow_two,MulChar.mul_apply]

#print axioms holomorphic
#print axioms square
end ThreeCubesResearch.HBMTranslatedHeckeArbitraryLift
