import Dec27GEVariance
import Dec26MAHallField
import Mathlib.Tactic.Linarith

/-! Every prescribed pair of nonzero cube cosets occurs as t and 1-t. -/
namespace ThreeCubesResearch.Dec27GE

open Finset

variable {p m : ℕ} [Fact p.Prime]

lemma pair_exists (hp : p-1 = 3*m) (hm : 8 ≤ m) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ t ∈ points p, pairKey m t = (a^m, b^m) := by
  have hpow {x : ZMod p} (hx : x ≠ 0) : x^m ∈ rootsOne p 3 := by
    rw [mem_rootsOne, ←pow_mul, mul_comm m, ←hp, ZMod.pow_card_sub_one_eq_one hx]
  let s := rootsOne p 3 ×ˢ rootsOne p 3
  let z := (a^m,b^m)
  have hz : z ∈ s := mem_product.mpr ⟨hpow ha,hpow hb⟩
  by_contra bad
  have h : (points p : Set (ZMod p)).MapsTo (pairKey m) (s.erase z) := by
    intro t ht
    have htn := mem_points.mp ht
    exact mem_erase.mpr ⟨fun e ↦ bad ⟨t,ht,e⟩, mem_product.mpr
      ⟨hpow htn.1,hpow (sub_ne_zero.mpr htn.2.symm)⟩⟩
  have hc := hit_cauchy h
  have hs : (s.erase z).card ≤ 8 := by
    have h3 := rootsOne_card (p := p) (m := 3) (by decide)
    have h9 : s.card ≤ 9 := by
      rw [show s = rootsOne p 3 ×ˢ rootsOne p 3 from rfl,card_product]
      exact Nat.mul_le_mul h3 h3
    rw [card_erase_of_mem hz]
    omega
  have hcomp := hc.trans (Nat.mul_le_mul hs
    (Nat.add_le_add_left (hit_bound (p := p) (m := m) (by omega)) _))
  let k := m-2
  have hk : 6 ≤ k := by unfold k; omega
  rw [points_card, show p-2 = 3*k+5 by unfold k; omega,
    show m-1 = k+1 by unfold k; omega, show m-2 = k from rfl] at hcomp
  nlinarith

theorem joint_cube_cosets (hp : 23 ≤ p) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ t ∈ points p, (∃ x : ZMod p, x^3 = t/a) ∧ (∃ y : ZMod p, y^3 = (1-t)/b) := by
  by_cases h1 : p%3 = 1
  · let m := p/3
    have hm : 8 ≤ m := by unfold m; omega
    have hpm : p-1 = 3*m := by unfold m; omega
    obtain ⟨t,ht,he⟩ := pair_exists hpm hm ha hb
    have hta : t^m = a^m := congrArg Prod.fst he
    have htb : (1-t)^m = b^m := congrArg Prod.snd he
    refine ⟨t,ht,MAHall.cube_of_pow hpm (by omega) ?_,
      MAHall.cube_of_pow hpm (by omega) ?_⟩
    · rw [div_pow,hta,div_self (pow_ne_zero _ ha)]
    · rw [div_pow,htb,div_self (pow_ne_zero _ hb)]
  have h0 : p%3 ≠ 0 := by
    intro h
    have hpr : p.Prime := Fact.out
    have he := (hpr.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)
    omega
  have cube (x : ZMod p) (hx : x ≠ 0) : ∃ y : ZMod p, y^3 = x := by
    refine ⟨x^((2*p-1)/3),?_⟩
    rw [←pow_mul,show (2*p-1)/3*3=(p-1)*2+1 by omega,pow_add,pow_mul,
      ZMod.pow_card_sub_one_eq_one hx]
    simp
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (points p).card by rw [points_card]; omega)
  obtain ⟨h0t,h1t⟩ := mem_points.mp ht
  exact ⟨t,ht,cube _ (div_ne_zero h0t ha),
    cube _ (div_ne_zero (sub_ne_zero.mpr h1t.symm) hb)⟩

theorem weighted_unit_cubes (hp : 23 ≤ p) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ x^3 + a*y^3 = b := by
  have h1 : 1/b ≠ 0 := div_ne_zero one_ne_zero hb
  have h2 : a/b ≠ 0 := div_ne_zero ha hb
  obtain ⟨t,ht,⟨x,hx⟩,⟨y,hy⟩⟩ := joint_cube_cosets hp h1 h2
  obtain ⟨ht0,ht1⟩ := mem_points.mp ht
  refine ⟨x,y,?_,?_,?_⟩
  · intro h
    apply (div_ne_zero ht0 h1)
    rw [← hx,h]; simp
  · intro h
    apply (div_ne_zero (sub_ne_zero.mpr ht1.symm) h2)
    rw [← hy,h]; simp
  · rw [hx,hy]
    field_simp
    ring

#print axioms pair_exists
#print axioms joint_cube_cosets
#print axioms weighted_unit_cubes

end ThreeCubesResearch.Dec27GE
