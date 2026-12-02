import HBMTranslatedNormIdeal
import HBMTranslatedDegreeOne
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! Identification of the good-prime sieve factor for the exact cubic field
and form used in the translated application. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedGoodFactor
open Polynomial NumberField PrimeDenominatorForms HBMTranslatedNormIdeal HBMTranslatedDegreeOne
variable (a b c d : ℤ) [hir : Fact (Irreducible (polynomial a b c d))]
local notation "P" => polynomial a b c d
local notation "K" => AdjoinRoot P
local notation "U" => gen a b c d
local notation "θ" => AdjoinRoot.root P

def monicForm : ℤ[X] := X^3-C b*X^2+C (a*c)*X-C (a^2*d)

theorem minimal (ha : a≠0) : minpoly ℤ U=monicForm a b c d := by
  let G := monicForm a b c d
  have haQ : (a:ℚ)≠0 := by exact_mod_cast ha
  have hP : (P).natDegree=3 := by unfold polynomial; compute_degree!
  have mono : G.Monic := by dsimp [G,monicForm]; monicity!
  have irred : Irreducible (G.map (algebraMap ℤ ℚ)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have deg : (G.map (algebraMap ℤ ℚ)).natDegree=3 := by
        rw [mono.natDegree_map]
        dsimp only [G,monicForm]
        compute_degree!
      rw [deg]; decide
    intro z hz
    apply hir.out.not_isRoot_of_natDegree_ne_one (by omega) (x:= -z/a)
    simp [Polynomial.IsRoot,G,monicForm] at hz
    simp [Polynomial.IsRoot,polynomial]
    field_simp [haQ]
    linear_combination -hz
  have eval0 : aeval ((U:𝓞 K):K) (G.map (algebraMap ℤ ℚ))=0 := by
    have eq : (a:K)*θ^3+(b:K)*θ^2+(c:K)*θ+(d:K)=0 := by
      have E : aeval θ P=0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
      change aeval θ (C (a:ℚ)*X^3+C (b:ℚ)*X^2+C (c:ℚ)*X+C (d:ℚ))=0 at E
      simpa only [map_add,map_mul,map_pow,aeval_C,aeval_X,map_intCast] using E
    rw [aeval_map_algebraMap]
    simp [G,monicForm,gen]
    linear_combination -((a:K)^2)*eq
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ)
  rw [←minpoly.isIntegrallyClosed_eq_field_fractions ℚ K (U).isIntegral]
  exact (minpoly.eq_of_irreducible_of_monic irred eval0 (mono.map _)).symm

/-- A field generator has nonzero conductor exponent, so only finitely many
rational primes are discarded in the Kummer–Dedekind comparison. -/
theorem exponent_of_generator {L : Type*} [Field L] [NumberField L] (t : 𝓞 L)
    (primitive : Algebra.adjoin ℚ {algebraMap (𝓞 L) L t}=⊤) : RingOfIntegers.exponent t≠0 := by
  have ne : (algebraMap (𝓞 L) L) (aeval t (derivative (minpoly ℤ t)))≠0 := by
    have h := (Algebra.IsSeparable.isSeparable ℚ ((algebraMap (𝓞 L) L) t)).aeval_derivative_ne_zero
      (minpoly.aeval ℚ ((algebraMap (𝓞 L) L) t))
    rwa [minpoly.isIntegrallyClosed_eq_field_fractions ℚ L t.isIntegral,derivative_map,
      aeval_map_algebraMap,aeval_algebraMap_apply] at h
  change (Ideal.under ℤ (conductor ℤ t)).absNorm≠0
  apply Ideal.absNorm_eq_zero_iff.not.2 (Ideal.under_ne_bot ℤ ?_)
  intro h
  have eq := conductor_mul_differentIdeal ℤ ℚ L t primitive
  rw [h,Ideal.bot_mul,eq_comm,Ideal.span_singleton_eq_bot] at eq
  exact ne (by rw [eq,map_zero])

theorem good_exponent (ha : a≠0) : RingOfIntegers.exponent U≠0 := by
  apply exponent_of_generator
  let A := Algebra.adjoin ℚ {algebraMap (𝓞 K) K U}
  have hg : (U:K)∈A := Algebra.subset_adjoin (Set.mem_singleton _)
  have hconst := A.algebraMap_mem (-(a:ℚ))⁻¹
  have haK : (a:K)≠0 := by exact_mod_cast ha
  have root : θ ∈ A := by
    have hm := A.mul_mem hconst hg
    have eq : algebraMap ℚ K (-(a:ℚ))⁻¹ * (U:K)=θ := by
      change algebraMap ℚ K (-(a:ℚ))⁻¹ * ( -((a:K)*θ))=θ
      rw [map_inv₀,map_neg,map_intCast]
      field_simp [haK]
    rwa [eq] at hm
  have htop := (AdjoinRoot.powerBasis hir.out.ne_zero).adjoin_gen_eq_top
  rw [eq_top_iff]
  apply (le_of_eq htop.symm).trans
  apply Algebra.adjoin_le
  rw [Set.singleton_subset_iff,AdjoinRoot.powerBasis_gen]
  dsimp only [A] at root
  exact root

variable {p : ℕ} [Fact p.Prime]

/-- At p not dividing a or the conductor exponent, the actual cubic roots
are in bijection with the degree-one prime ideals of its number field. -/
noncomputable def primes_to_roots (ha : (a:ZMod p)≠0)
    (hp : ¬p∣RingOfIntegers.exponent U) :
    {I : Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K) // I.1.inertiaDeg ℤ=1} ≃
      HBMTranslatedLocalDensity.Roots (a:ZMod p) b c d := by
  have ai : a≠0 := by rintro rfl; simp at ha
  apply (degree_one_primes U hp).trans
  rw [minimal a b c d ai]
  refine { toFun := fun t => ⟨-t.1/(a:ZMod p),?_⟩
           invFun := fun t => ⟨-(a:ZMod p)*t.1,?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · have e := t.2
    simp [Polynomial.IsRoot,monicForm] at e
    unfold HBMTranslatedLocalDensity.form
    field_simp [ha]
    linear_combination -e
  · have e := t.2
    dsimp only [HBMTranslatedLocalDensity.form] at e
    simp [Polynomial.IsRoot,monicForm]
    linear_combination -(a:ZMod p)^2*e
  · intro t
    apply Subtype.ext
    dsimp
    field_simp
  · intro t
    apply Subtype.ext
    dsimp
    field_simp
theorem good_factor (ha : (a:ZMod p)≠0) (hp : ¬p∣RingOfIntegers.exponent U) :
    (Fintype.card (HBMTranslatedLocalDensity.PrimitiveZeros (a:ZMod p) b c d):ℚ)/((p:ℚ)^2-1)=
      (Nat.card {I : Ideal.primesOver (Ideal.span {(p:ℤ)}) (𝓞 K) // I.1.inertiaDeg ℤ=1}:ℚ)/(p+1) := by
  rw [HBMTranslatedLocalDensity.primitive_density ha,Nat.card_congr (primes_to_roots a b c d ha hp),Nat.card_eq_fintype_card]

#print axioms good_factor
#print axioms good_exponent
#print axioms minimal
#print axioms primes_to_roots
end ThreeCubesResearch.HBMTranslatedGoodFactor
