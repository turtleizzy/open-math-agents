import HBMTranslatedHeckeArbitraryLift

/-! Positive-generator realizations multiply with the corresponding
sum of archimedean coordinates. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeMultiplyLift
open NumberField NumberField.Units HBMTranslatedIdealCounting HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckePositiveLift
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem arch_add (t w : Fin (rank K)→ℝ) (x : Kˣ) :
    arch K (t+w) x=arch K t x*arch K w x := by
  apply Multiplicative.toAdd.injective
  change (((∑ i,(t i+w i)*coord K x i):ℝ):AddCircle (1:ℝ))=
    (((∑ i,t i*coord K x i):ℝ):AddCircle (1:ℝ))+(((∑ i,w i*coord K x i):ℝ):AddCircle (1:ℝ))
  simp only [add_mul,Finset.sum_add_distrib,QuotientAddGroup.mk_add]

theorem multiply (Q : NZ K) {χ ψ : MulChar ((𝓞 K)⧸Q.val) ℂ} {t w : Fin (rank K)→ℝ}
    {u v : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase}
    (r : HBMTranslatedHeckePositiveLift.Realizes Q χ t u) (k : HBMTranslatedHeckePositiveLift.Realizes Q ψ w v) : HBMTranslatedHeckePositiveLift.Realizes Q (χ*ψ) (t+w) (u*v) := by
  intro J α ca
  obtain ⟨a,an,ax⟩ := r J α ca
  obtain ⟨b,bn,bx⟩ := k J α ca
  refine ⟨a*b,by rw [norm_mul,an,bn,mul_one],?_⟩
  intro x xp
  have iv (I : NZ K) : idealValue Q.val (u*v) I=idealValue Q.val u I*idealValue Q.val v I := by
    by_cases gc : I.val⊔Q.val=⊤ <;> simp [idealValue,gc,MonoidHom.mul_apply,value_mul]
  rw [arch_add,value_mul,iv,MulChar.mul_apply,mul_div_mul_comm,ax x xp,bx x xp];ring

#print axioms multiply
end ThreeCubesResearch.HBMTranslatedHeckeMultiplyLift
