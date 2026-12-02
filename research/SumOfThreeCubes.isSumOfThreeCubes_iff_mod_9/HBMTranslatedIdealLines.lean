import HBMTranslatedGoodFactor
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Data.Nat.Squarefree

/-! Reduction of integral ideals having squarefree absolute norm to single
residue lines. The conductor gives injectivity of the root labels. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealLines
open NumberField Ideal Polynomial HBMTranslatedGoodFactor HBMTranslatedNormIdeal PrimeDenominatorForms

/-- Every finite commutative ring of squarefree cardinality is the prime
subring on its own cardinality. No products of local coordinates need be chosen. -/
noncomputable def squarefreeRing (R : Type*) [CommRing R] [Fintype R] {n : ℕ}
    (sz : Fintype.card R=n) (sq : Squarefree n) : R ≃+* ZMod n := by
  have pos : ringChar R≠0 := CharP.char_ne_zero_of_finite R _
  have rhs : n∣ringChar R := by
    rw [←Nat.prod_primeFactors_of_squarefree sq,Nat.prod_primeFactors_dvd_iff pos]
    intro p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.1 hp
    let : Fact p.Prime := ⟨pr⟩
    exact Nat.mem_primeFactors.2 ⟨pr,(prime_dvd_char_iff_dvd_card p).2 (sz ▸ dv),pos⟩
  have char : ringChar R=n := Nat.dvd_antisymm (sz ▸ ringChar.dvd (Nat.cast_card_eq_zero R)) rhs
  let : CharP R n := char ▸ (inferInstance : CharP R (ringChar R))
  exact (ZMod.ringEquiv R sz).symm

variable {K : Type*} [Field K] [NumberField K]

noncomputable def residue (I : Ideal (𝓞 K)) {q : ℕ} (sz : I.absNorm=q) (sq : Squarefree q) :
    (𝓞 K) →+* ZMod q := by
  let : Finite ((𝓞 K) ⧸ I) := (Ideal.absNorm_ne_zero_iff I).1 (sz.trans_ne sq.ne_zero)
  let : Fintype ((𝓞 K) ⧸ I) := Fintype.ofFinite _
  have card : Fintype.card ((𝓞 K) ⧸ I)=q := by
    rw [←Nat.card_eq_fintype_card]
    exact sz
  exact (squarefreeRing _ card sq).toRingHom.comp (Ideal.Quotient.mk I)

theorem residue_vanish {I : Ideal (𝓞 K)} {q : ℕ} (sz : I.absNorm=q) (sq : Squarefree q)
    (x : 𝓞 K) : residue I sz sq x=0 ↔ x∈I := by
  unfold residue
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingHom.coe_coe,EmbeddingLike.map_eq_zero_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- Two homomorphisms from the maximal order to Z/q are equal if they agree
on the generator and its conductor exponent is invertible modulo q. -/
theorem ext_on_generator {q : ℕ} (t : 𝓞 K) (hc : IsUnit (RingOfIntegers.exponent t:ZMod q))
    (f g : (𝓞 K) →+* ZMod q) (onGen : f t=g t) : f=g := by
  have agree (w : 𝓞 K) (hw : w∈Algebra.adjoin ℤ {t}) : f w=g w := by
    induction hw using Algebra.adjoin_induction with
    | mem x hx => simpa [Set.mem_singleton_iff.1 hx] using onGen
    | algebraMap z => simp [algebraMap_int_eq]
    | add x y _ _ hx hy => simp only [map_add,hx,hy]
    | mul x y _ _ hx hy => simp only [map_mul,hx,hy]
  let C := RingOfIntegers.exponent t
  have conductor_mem : (C:𝓞 K)∈conductor ℤ t := by
    have h : (C:ℤ)∈Ideal.under ℤ (conductor ℤ t) := by
      rw [←Int.ideal_span_absNorm_eq_self (Ideal.under ℤ (conductor ℤ t))]
      exact Ideal.mem_span_singleton_self _
    change algebraMap ℤ (𝓞 K) (C:ℤ)∈conductor ℤ t at h
    simpa only [map_natCast] using h
  ext1 z
  have eq := agree ((C:𝓞 K)*z) ((mem_conductor_iff.1 conductor_mem) z)
  simp only [map_mul,map_natCast] at eq
  exact hc.mul_right_inj.1 eq

section cubic
variable (a b c d : ℤ) [Fact (Irreducible (polynomial a b c d))]
local notation "P" => polynomial a b c d
local notation "L" => AdjoinRoot P
local notation "O" => 𝓞 L
local notation "U" => gen a b c d

noncomputable def slope {q : ℕ} (I : Ideal O) (sz : I.absNorm=q) (sq : Squarefree q)
    (ha : IsUnit (a:ZMod q)) : ZMod q := -(↑(ha.unit⁻¹):ZMod q)*residue I sz sq U

private theorem slope_eq {q : ℕ} (I : Ideal O) (sz : I.absNorm=q) (sq : Squarefree q)
    (ha : IsUnit (a:ZMod q)) :
    (a:ZMod q)*slope a b c d I sz sq ha= -(residue I sz sq U) := by
  unfold slope
  calc
    _ = -(((ha.unit:ZMod q)*(↑(ha.unit⁻¹):ZMod q))*residue I sz sq U) := by rw [ha.unit_spec]; ring
    _ = _ := by simp

theorem slope_root {q : ℕ} (I : Ideal O) (sz : I.absNorm=q) (sq : Squarefree q)
    (ai : a≠0) (ha : IsUnit (a:ZMod q)) :
    let t := slope a b c d I sz sq ha
    (a:ZMod q)*t^3+(b:ZMod q)*t^2+(c:ZMod q)*t+(d:ZMod q)=0 := by
  let R := residue I sz sq
  let t := slope a b c d I sz sq ha
  have min0 := minpoly.aeval ℤ U
  rw [minimal a b c d ai] at min0
  have e := congrArg R min0
  change R (aeval U (monicForm a b c d))=R 0 at e
  simp only [monicForm,map_add,map_sub,map_mul,map_pow,aeval_X,aeval_C,algebraMap_int_eq,Int.coe_castRingHom,map_intCast,map_zero] at e
  have rel : R U= -(a:ZMod q)*t := by
    have h := slope_eq a b c d I sz sq ha
    change (a:ZMod q)*t= -R U at h
    linear_combination h
  rw [rel] at e
  push_cast at e
  change (a:ZMod q)*t^3+(b:ZMod q)*t^2+(c:ZMod q)*t+(d:ZMod q)=0
  apply (ha.pow 2).mul_right_inj.1
  linear_combination -e

theorem slope_unit {q : ℕ} (I : Ideal O) (sz : I.absNorm=q) (sq : Squarefree q)
    (ai : a≠0) (ha : IsUnit (a:ZMod q)) (hd : IsUnit (d:ZMod q)) :
    IsUnit (slope a b c d I sz sq ha) := by
  let t := slope a b c d I sz sq ha
  have e := slope_root a b c d I sz sq ai ha
  change (a:ZMod q)*t^3+(b:ZMod q)*t^2+(c:ZMod q)*t+(d:ZMod q)=0 at e
  have prod : t*(-((a:ZMod q)*t^2+(b:ZMod q)*t+(c:ZMod q)))=(d:ZMod q) := by linear_combination -e
  exact isUnit_of_mul_isUnit_left (prod.symm ▸ hd)

/-- Every squarefree-norm ideal prime to the leading coefficient selects
one exact line of the integral binary norm form. -/
theorem on_line {q : ℕ} (I : Ideal O) (sz : I.absNorm=q) (sq : Squarefree q)
    (ha : IsUnit (a:ZMod q)) (x y : ℤ) :
    (a:O)*x+U*y∈I ↔ (x:ZMod q)=slope a b c d I sz sq ha*(y:ZMod q) := by
  rw [←residue_vanish sz sq]
  simp only [map_add,map_mul,map_intCast]
  have h := slope_eq a b c d I sz sq ha
  constructor
  · intro e
    apply ha.mul_right_inj.1
    linear_combination e-(y:ZMod q)*h
  · intro e
    linear_combination (a:ZMod q)*e+(y:ZMod q)*h

/-- Distinct ideals of the same good squarefree norm give distinct slopes. -/
theorem slope_injective {q : ℕ} {I J : Ideal O} (hI : I.absNorm=q) (hJ : J.absNorm=q)
    (sq : Squarefree q) (ha : IsUnit (a:ZMod q)) (hc : IsUnit (RingOfIntegers.exponent U:ZMod q))
    (eq : slope a b c d I hI sq ha=slope a b c d J hJ sq ha) : I=J := by
  have aI := slope_eq a b c d I hI sq ha
  have aJ := slope_eq a b c d J hJ sq ha
  have equal : residue I hI sq U=residue J hJ sq U := by rw [eq] at aI; linear_combination aI-aJ
  have same := ext_on_generator U hc _ _ equal
  ext x
  rw [←residue_vanish hI sq,←residue_vanish hJ sq,same]
#print axioms on_line
#print axioms slope_root
#print axioms slope_unit
#print axioms slope_injective
end cubic

#print axioms squarefreeRing
#print axioms residue_vanish
#print axioms ext_on_generator
end ThreeCubesResearch.HBMTranslatedIdealLines
