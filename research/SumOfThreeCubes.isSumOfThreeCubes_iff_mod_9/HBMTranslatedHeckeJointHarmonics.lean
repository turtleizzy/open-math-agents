import HBMTranslatedHeckeIntegralModePNT

/-! A coherent choice of two angular ideal characters and all their
Fourier products. Each product realizes exactly the corresponding joint mode. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeJointHarmonics
open NumberField NumberField.Units Finset HBMTranslatedIdealCounting HBMTranslatedHeckeExtension
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeEvenLift
  HBMTranslatedHeckeIntegerHarmonics HBMTranslatedHeckePositiveLift FractionalIdeal
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
abbrev Char (K : Type*) [Field K] [NumberField K] := (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase

def axis (i : Fin (rank K)) (j : ℤ) (l : Fin (rank K)) : ℤ := if l=i then j else 0

theorem axis_phase (i : Fin (rank K)) (j : ℤ) (x : Kˣ) :
    arch K (integer (axis i j)) x=arch K (integer (axis i 1)) x ^j := by
  apply Multiplicative.toAdd.injective
  change (((∑ l,((axis i j l:ℤ):ℝ)*coord K x l):ℝ):AddCircle (1:ℝ))=
    j • (((∑ l,((axis i 1 l:ℤ):ℝ)*coord K x l):ℝ):AddCircle (1:ℝ))
  simp only [axis,apply_ite (fun z : ℤ => (z:ℝ)),Int.cast_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Int.cast_one,one_mul,←QuotientAddGroup.mk_zsmul,zsmul_eq_mul]

theorem pair_phase (i l : Fin (rank K)) (j k : ℤ) (x : Kˣ) :
    arch K (integer (axis i j+axis l k)) x=
      arch K (integer (axis i 1)) x^j*arch K (integer (axis l 1)) x^k := by
  have e : integer (axis i j+axis l k)=integer (axis i j)+integer (axis l k) := by ext; simp [integer]
  rw [e,arch_add,axis_phase,axis_phase l k]

theorem coherent (i l : Fin (rank K)) : ∃ ψ φ : Char K,∀ j k : ℤ,∀ x : Kˣ,
    (ψ^j*φ^k) (toPrincipalIdeal (𝓞 K) K x)=arch K (integer (axis i j+axis l k)) x := by
  obtain ⟨ψ,ps⟩:=descend (axis i 1)
  obtain ⟨φ,ph⟩:=descend (axis l 1)
  exact ⟨ψ,φ,fun j k x => by simp [ps,ph,pair_phase,MonoidHom.mul_apply]⟩

theorem nonzero {i l : Fin (rank K)} (il : i≠l) {j k : ℤ} (jk : ¬(j=0 ∧ k=0)) :
    axis i j+axis l k≠0 := by
  intro z;apply jk
  exact ⟨by simpa [axis,il] using congrFun z i,by simpa [axis,Ne.symm il] using congrFun z l⟩

theorem supplied (k : Fin (rank K)→ℤ) (ψ : Char K)
    (p : ∀ a : Kˣ,ψ (toPrincipalIdeal (𝓞 K) K a)=arch K (integer k) a)
    (Q : NZ K) (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) (t : Fin (rank K)→ℝ) (ν : Char K)
    (r : Realizes Q χ t ν) : Realizes Q χ (t+integer k) (ν/ψ) := by
  intro J α ca
  obtain ⟨c,hc,eq⟩ := r J α ca
  refine ⟨c/value (ψ (FractionalIdeal.mk0 K J)),by rw [norm_div,hc,value_norm,_root_.div_one],?_⟩
  intro x xp
  have e := congrArg value (p (fieldUnit J x))
  rw [←HBMTranslatedHeckeIntegerHarmonics.principal,map_mul,value_mul] at e
  have iv (I : NZ K) : idealValue Q.val (ν/ψ) I=idealValue Q.val ν I/value (ψ (FractionalIdeal.mk0 K I)) := by
    by_cases gc : I.val⊔Q.val=⊤ <;> simp [idealValue,gc,MonoidHom.div_apply,value_div]
  rw [arch_add,value_mul,←e,iv]
  have b := eq x xp
  field_simp [value_ne_zero] at b ⊢
  linear_combination b

#print axioms coherent
#print axioms supplied
end ThreeCubesResearch.HBMTranslatedHeckeJointHarmonics
