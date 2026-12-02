import HBMTranslatedHeckeJointHarmonics
import HBMTranslatedHeckeAngular

/-! Exact identification of the two-dimensional Fourier coefficients of
a degree-one prime-ideal annulus, using coherent characters on ideals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrimeAngles
open NumberField Finset AddCircle HBMTranslatedIdealCounting HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeJointHarmonics HBMTranslatedHeckeTentDegreeOne HBMTranslatedHeckeEuler
  HBMTranslatedHeckePositivity HBMTranslatedHeckeSharpDegreeOne HBMTranslatedHeckeVonMangoldt
  HBMTranslatedHeckePhase
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def repr (z : Phase) : ℝ := Classical.choose (QuotientAddGroup.mk_surjective z.toAdd)

theorem repr_val (z : Phase) (j : ℤ) :
    fourier j (repr z:AddCircle (1:ℝ))=HBMTranslatedHeckeEvenLift.value (z^j) := by
  have e : (repr z:AddCircle (1:ℝ))=z.toAdd := Classical.choose_spec (QuotientAddGroup.mk_surjective z.toAdd)
  rw [e,fourier_apply,toCircle_zsmul,HBMTranslatedHeckeEvenLift.value,map_zpow]
  simp [unitCircle,AddCircle.homeomorphCircle_apply]

def angle (ψ : Char K) (v : Power K) : ℝ := repr ((ψ (FractionalIdeal.mk0 K v.1.val))⁻¹^(v.2+1))

def points (K : Type*) [Field K] [NumberField K] (Z : ℝ) : Finset (Power K) :=
  (box K ⌊Z⌋₊).filter (fun v => (height v).Prime)

def annulus (K : Type*) [Field K] [NumberField K] (X Z : ℝ) := points K Z \ points K X

theorem interval (a : PrimeIdeals K→ℂ) {X Z : ℝ} (le : X≤Z) :
    (∑ v∈annulus K X Z,coefficient a v)=prime a Z-prime a X := by
  unfold annulus prime
  apply eq_sub_of_add_eq
  apply Finset.sum_sdiff
  intro v hv
  obtain ⟨h,hp⟩:=mem_filter.1 hv
  exact mem_filter.2 ⟨(mem_box ..).2 (((mem_box ..).1 h).trans (Nat.floor_mono le)),hp⟩

theorem value_zpow (u : Phase) (j : ℤ) :
    HBMTranslatedHeckeEvenLift.value (u^j)=(HBMTranslatedHeckeEvenLift.value u)^j := by
  simp [HBMTranslatedHeckeEvenLift.value]

theorem value_pow (u : Phase) (n : ℕ) :
    HBMTranslatedHeckeEvenLift.value (u^n)=(HBMTranslatedHeckeEvenLift.value u)^n := by
  simp [HBMTranslatedHeckeEvenLift.value]

theorem twist (Q : Ideal (𝓞 K)) (ν ψ φ : Char K) (j k : ℤ) (v : Power K) :
    coefficient (imprimitive Q ν) v*fourier j (angle ψ v:AddCircle (1:ℝ))*
      fourier k (angle φ v:AddCircle (1:ℝ))=coefficient (imprimitive Q (ν/(ψ^j*φ^k))) v := by
  rw [angle,angle,repr_val,repr_val]
  unfold coefficient imprimitive
  by_cases gc : v.1.val.val⊔Q=⊤
  · simp only [if_pos gc,MonoidHom.div_apply,MonoidHom.mul_apply,MonoidHom.zpow_apply,
      map_div,map_mul,map_zpow,Circle.coe_div,Circle.coe_mul,Circle.coe_zpow,
      value_zpow,value_pow,HBMTranslatedHeckeEvenLift.value_inv]
    unfold HBMTranslatedHeckeEvenLift.value
    rw [div_pow,mul_pow,div_eq_mul_inv,mul_inv,←inv_pow,←inv_pow]
    simp only [inv_zpow',←zpow_natCast,←zpow_mul]
    ring_nf
  · simp [gc]

theorem spectrum (Q : Ideal (𝓞 K)) (ν ψ φ : Char K) (j k : ℤ) {X Z : ℝ} (le : X≤Z) :
    HBMTranslatedHeckeAngular.coefficient (annulus K X Z) (coefficient (imprimitive Q ν))
      (angle ψ) (angle φ) j k=
      prime (imprimitive Q (ν/(ψ^j*φ^k))) Z-prime (imprimitive Q (ν/(ψ^j*φ^k))) X := by
  rw [←interval _ le];unfold HBMTranslatedHeckeAngular.coefficient
  exact Finset.sum_congr rfl (fun v _ => twist Q ν ψ φ j k v)

#print axioms spectrum
end ThreeCubesResearch.HBMTranslatedHeckePrimeAngles
