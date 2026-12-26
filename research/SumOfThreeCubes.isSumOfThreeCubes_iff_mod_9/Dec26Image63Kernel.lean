import Dec26CubicJacobi

/-! The kernel of an Eisenstein cubic character over a prime field. -/
namespace ThreeCubesResearch.PrimeImage
open EisensteinResidual

variable {p : ℕ} [hp : Fact p.Prime] {χ : MulChar (ZMod p) Eis}

theorem field_generator (p : ℕ) [Fact p.Prime] :
    ∃ g : ZMod p, IsPrimitiveRoot g (p-1) := by
  obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=(ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card,Fintype.card_units,ZMod.card] at hu
  exact ⟨u,IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hu)⟩

theorem char_cube (ho : orderOf χ=3) {a : ZMod p} (ha : a ≠ 0) : (χ a)^3=1 := by
  rw [←MulChar.pow_apply' χ (by decide : (3:ℕ)≠0),←ho,pow_orderOf_eq_one,
    MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]

theorem generator_order (ho : orderOf χ=3) {g : ZMod p} (hg : IsPrimitiveRoot g (p-1)) :
    orderOf (χ g)=3 := by
  have h1 := hp.out.two_le
  have : NeZero (p-1) := ⟨by omega⟩
  apply orderOf_eq_prime (char_cube ho (hg.isUnit (by omega)).ne_zero)
  intro h
  have he : χ=1 := by
    apply MulChar.ext'
    intro a
    by_cases ha : a=0
    · rw [ha, MulChar.map_zero, MulChar.map_zero]
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
    obtain ⟨i,_,hi⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
    rw [←hi,map_pow,h,one_pow]
  rw [he,orderOf_one] at ho
  omega

theorem kernel_iff (ho : orderOf χ=3) {a : ZMod p} (ha : a ≠ 0) :
    χ a=1 ↔ ∃ u : ZMod p, u^3=a := by
  constructor
  · intro h
    have h1 := hp.out.two_le
    have : NeZero (p-1) := ⟨by omega⟩
    obtain ⟨g,hg⟩ := field_generator p
    obtain ⟨i,_,hi⟩ := hg.eq_pow_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
    rw [←hi,map_pow] at h
    have dv := orderOf_dvd_of_pow_eq_one h
    rw [generator_order ho hg] at dv
    obtain ⟨k,hk⟩ := dv
    exact ⟨g^k,by rw [←pow_mul,mul_comm k,←hk,hi]⟩
  · rintro ⟨u,hu⟩
    have nu : u≠0 := fun h => ha (by rw [←hu,h,zero_pow (by decide : (3:ℕ) ≠ 0)])
    rw [←hu,map_pow,char_cube ho nu]

end ThreeCubesResearch.PrimeImage
