import Dec26InertSymbol
import Dec26Image63Kernel

/-! Split-prime analogues of Dec26CubicFrobenius and Dec26CubicReciprocity.
A single Frobenius on the cubic Gauss sum retains a factor of the rational
prime p and gives the inverse of the character evaluated at q. -/
namespace ThreeCubesResearch.PrimeImage
open EisensteinResidual CubicJacobi CubicFrobenius MulChar AddChar Finset

variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

theorem split_reduction (h : q%3=1) : Nonempty (Eis →+* ZMod q) := by
  have hq' := hq.out.two_le
  obtain ⟨g,hg⟩ := field_generator q
  let u := g^((q-1)/3)
  have hu : IsPrimitiveRoot u 3 :=
    IsPrimitiveRoot.pow (by omega : 0<q-1) hg (by omega)
  have he := third hu.pow_eq_one (hu.ne_one (by decide))
  have e : u*u=(-1:ℤ) • (1:ZMod q)+(-1:ℤ) • u := by
    simp only [zsmul_eq_mul,Int.cast_neg,Int.cast_one,mul_one]
    exact he
  exact ⟨(QuadraticAlgebra.lift ⟨u,e⟩ : Eis →ₐ[ℤ] ZMod q).toRingHom⟩

variable {F : Type*} [Field F] [CharP F q]
include hq

theorem split_faithful (h : q%3=1) (f : Eis →+* F) {a : Eis} (ha : a^3=1)
    (he : f a = 1) : a=1 := by
  by_contra hn
  have hc := congrArg f (third ha hn)
  simp only [map_add,map_mul,map_neg,map_one,he] at hc
  have nz : ((3:ℕ):F)≠0 := by
    rw [Ne,CharP.cast_eq_zero_iff F q,Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three]
    omega
  apply nz
  push_cast
  linear_combination hc

theorem split_keeps_order (h : q%3=1) (f : Eis →+* F) {χ : MulChar (ZMod p) Eis}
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
      apply split_faithful h f (char_cube ho hu.ne_zero)
      rw [←MulChar.ringHomComp_apply,hx,MulChar.one_apply hu]
    · rw [MulChar.map_nonunit _ hu,MulChar.map_nonunit _ hu]
  rw [ht,orderOf_one] at ho
  omega

theorem frob_once (ne : p≠q) (h : q%3=1) {χ : MulChar (ZMod p) F}
    (hc : χ^3=1) (ψ : AddChar (ZMod p) F) :
    χ q * gaussSum χ ψ ^ q = gaussSum χ ψ := by
  have hu := isUnit_iff_ne_zero.mpr (separated ne)
  have eq : χ^q=χ := by
    have hh : q=3*((q-1)/3)+1 := by omega
    conv => lhs;arg 2;rw [hh]
    rw [pow_succ,pow_mul,hc,one_pow,one_mul]
  have hh := gaussSum_mulShift χ ψ hu.unit
  rw [hu.unit_spec] at hh
  rw [gaussSum_frob,eq,AddChar.pow_mulShift]
  exact hh

theorem split_gauss (ne : p≠q) (h : q%3=1) {χ : MulChar (ZMod p) F}
    (ho : orderOf χ=3) {ψ : AddChar (ZMod p) F} (hpψ : ψ.IsPrimitive) :
    χ q * ((p:F) * jacobiSum χ χ)^((q-1)/3)=1 := by
  have hc : χ^3=1 := ho ▸ pow_orderOf_eq_one χ
  have cpp : (p:F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F q,Nat.prime_dvd_prime_iff_eq hq.out hp.out]
    exact Ne.symm ne
  have cv : χ≠1 := by intro he;rw [he,orderOf_one] at ho;omega
  have gne := gaussSum_ne_zero_of_nontrivial (by rwa [ZMod.card] : (Fintype.card (ZMod p):F)≠0) cv hpψ
  have e := gaussSum_pow_eq_prod_jacobiSum (show 2≤orderOf χ by omega) hpψ
  have hs : Ico 1 (3-1:ℕ)={1} := by ext i;simp
  rw [ho,MulChar.val_neg_one_eq_one_of_odd_order (by decide) hc,hs,prod_singleton,pow_one,
    ZMod.card,one_mul] at e
  have ff := frob_once ne h hc ψ
  apply mul_right_cancel₀ gne
  rw [←e,←pow_mul,mul_assoc,←pow_succ,show 3*((q-1)/3)+1=q by omega,one_mul]
  exact ff

theorem split_reciprocity (ne : p≠q) (h : q%3=1) (f : Eis →+* F)
    {χ : MulChar (ZMod p) Eis} (ho : orderOf χ=3) :
    f (χ q) * ((p:F) * f (jacobiSum χ χ))^((q-1)/3)=1 := by
  have hd : ringChar F ≠ ringChar (ZMod p) := by
    rw [ringChar.eq F q,ZMod.ringChar_zmod_n]
    exact Ne.symm ne
  let ψ := AddChar.FiniteField.primitiveChar (ZMod p) F hd
  let K := CyclotomicField ψ.n F
  let g := algebraMap F K
  let : CharP K q := (Algebra.charP_iff F K q).mp inferInstance
  have hh := split_gauss ne h (split_keeps_order h (g.comp f) ho) ψ.prim
  rw [jacobiSum_ringHomComp,MulChar.ringHomComp_apply] at hh
  apply g.injective
  rw [map_mul,map_pow,map_mul,map_natCast g,map_one]
  exact hh

end ThreeCubesResearch.PrimeImage
