import Dec26CubicFrobenius
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Cubic reciprocity for Jacobi generators at every inert rational prime.
The character still has order three after reduction in this characteristic. -/
namespace ThreeCubesResearch.CubicFrobenius
open EisensteinResidual CubicJacobi MulChar AddChar

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem third {R : Type*} [CommRing R] [IsDomain R] {a : R}
    (h : a^3=1) (ne : a≠1) : a*a=(-1)+(-1)*a := by
  have hx : a-1≠0 := sub_ne_zero.mpr ne
  have h' : (a-1)*(a*a-((-1)+(-1)*a))=0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hx)

theorem three_nonzero (F : Type*) [Field F] [CharP F q] (h : q%3=2) :
    ((3:ℕ):F) ≠ 0 := by
  rw [Ne,CharP.cast_eq_zero_iff F q,Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three]
  omega

theorem reduction (h : q%3=2) :
    Nonempty (Eis →+* AlgebraicClosure (ZMod q)) := by
  let K := AlgebraicClosure (ZMod q)
  let : NeZero ((3:ℕ):ZMod q) := ⟨three_nonzero (ZMod q) h⟩
  obtain ⟨u,hu⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 3
  have he := third hu.pow_eq_one (hu.ne_one (by decide))
  have e : u*u=(-1:ℤ) • (1:K)+(-1:ℤ) • u := by
    simp only [zsmul_eq_mul,Int.cast_neg,Int.cast_one,mul_one]
    exact he
  exact ⟨(QuadraticAlgebra.lift ⟨u,e⟩ : Eis →ₐ[ℤ] K).toRingHom⟩

variable {F : Type*} [Field F] [CharP F q]
include hq
theorem faithful (h : q%3=2) (f : Eis →+* F) {a : Eis} (ha : a^3=1)
    (he : f a = 1) : a=1 := by
  by_contra hn
  have hc := congrArg f (third ha hn)
  simp only [map_add,map_mul,map_neg,map_one,he] at hc
  apply three_nonzero F h
  push_cast
  linear_combination hc

theorem keeps_order (h : q%3=2) (f : Eis →+* F) {χ : MulChar (ZMod p) Eis}
    (ho : orderOf χ=3) : orderOf (χ.ringHomComp f)=3 := by
  have hc : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  apply orderOf_eq_prime
  · rw [MulChar.ringHomComp_pow,hc,MulChar.ringHomComp_one]
  intro hx
  have ht : χ=1 := by
    apply MulChar.ext'
    intro u
    by_cases hu : IsUnit u
    · rw [MulChar.one_apply hu]
      apply faithful h f
      · rw [← MulChar.pow_apply' χ (by decide : (3:ℕ)≠0),hc,MulChar.one_apply hu]
      · rw [← MulChar.ringHomComp_apply,hx,MulChar.one_apply hu]
    · rw [MulChar.map_nonunit _ hu,MulChar.map_nonunit _ hu]
  rw [ht,orderOf_one] at ho
  omega

theorem reciprocity (ne : p≠q) (h : q%3=2) (f : Eis →+* F)
    {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3) :
    (f (jacobiSum χ χ))^exponent q = f (χ q) := by
  have hd : ringChar F ≠ ringChar (ZMod p) := by
    rw [ringChar.eq F q,ZMod.ringChar_zmod_n]
    exact Ne.symm ne
  let ψ := AddChar.FiniteField.primitiveChar (ZMod p) F hd
  let K := CyclotomicField ψ.n F
  let g := algebraMap F K
  let : CharP K q := (Algebra.charP_iff F K q).mp inferInstance
  have hh := gauss_cubic ne h (keeps_order h (g.comp f) ho) ψ.prim
  rw [jacobiSum_ringHomComp,MulChar.ringHomComp_apply] at hh
  apply g.injective
  rw [map_pow]
  exact hh

end ThreeCubesResearch.CubicFrobenius
