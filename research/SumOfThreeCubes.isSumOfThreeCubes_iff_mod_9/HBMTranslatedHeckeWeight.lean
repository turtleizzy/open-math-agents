import HBMTranslatedHeckeIdealSeries

/-! The ideal Dirichlet series of the actual imprimitive Hecke
character, with the same omitted primes as the prime-ideal Fourier sums. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeWeight
open Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckeIdealSeries HBMTranslatedHeckePositivity
  HBMTranslatedHeckePhase HBMTranslatedHeckeUnitTwist
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def amplitude (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) : NZ K→*ℂ where
  toFun I := if I.val⊔Q=⊤ then (unitCircle (ν (FractionalIdeal.mk0 K I)):Circle) else 0
  map_one' := by simp
  map_mul' I J := by
    have cop : (I*J).val⊔Q=⊤ ↔ I.val⊔Q=⊤ ∧ J.val⊔Q=⊤ := by
      simp only [Submonoid.coe_mul,←Ideal.isCoprime_iff_sup_eq,IsCoprime.mul_left_iff]
    change I.val*J.val⊔Q=⊤ ↔ _ at cop
    by_cases hI : I.val⊔Q=⊤ <;> by_cases hJ : J.val⊔Q=⊤ <;> simp [cop,hI,hJ]

def normWeight (s : ℂ) : NZ K→*ℂ where
  toFun I := (norm K I:ℂ)^(-s)
  map_one' := by simp [HBMTranslatedIdealCounting.norm]
  map_mul' I J := by simp [HBMTranslatedIdealCounting.norm,natCast_mul_natCast_cpow]

def weight (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (s : ℂ) : NZ K→*ℂ :=
  amplitude Q ν * normWeight s

theorem absolute (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (s : ℂ) (I : NZ K) : ‖weight Q ν s I‖≤(norm K I:ℝ)^(-s.re) := by
  change ‖(if I.val⊔Q=⊤ then ((unitCircle (ν (FractionalIdeal.mk0 K I)):Circle):ℂ) else 0) *
    (norm K I:ℂ)^(-s)‖≤_
  rw [norm_mul,norm_natCast_cpow_of_pos (positive I),neg_re]
  by_cases good : I.val⊔Q=⊤
  · rw [if_pos good,Circle.norm_coe,one_mul]
  · simp [good,Real.rpow_nonneg]

theorem genuine (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    {s : ℂ} (hs : 1<s.re) :
    productValue (imprimitive Q ν) s=∑' I,weight Q ν s I := by
  apply HasProd.tprod_eq
  apply euler_ideals (weight Q ν s)
  · exact ((summable_ideals K hs).of_nonneg_of_le (fun I => norm_nonneg _) (absolute Q ν s)).of_norm
  · intro P
    apply (absolute Q ν s P.val).trans_lt
    rw [←Real.rpow_zero (norm K P.val:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast norm_gt_one P) (by linarith)

#print axioms genuine
end ThreeCubesResearch.HBMTranslatedHeckeWeight
