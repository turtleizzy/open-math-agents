import Dec29WildOneExpansion

/-! The next two coefficients contradict the values at the center of the disc. -/
namespace ThreeCubesResearch.WildOne

local notation "F" => ZMod 3
variable {O K : Type*} [CommRing O] [IsDomain O] [CommRing K] [IsDomain K] [CharP K 3]

namespace Jet

variable (J : Jet O K)

omit [IsDomain O] [IsDomain K] [CharP K 3] in
theorem center {B H R W : O} (hb : J.e (J.r B) = 0)
    (hh : J.e (J.r H) = 0) (hr : J.e (J.r R) = 0) (hw : J.e (J.r W) = 0) :
    J.e (J.d (corr J.p H B R W)) = -J.e (J.d B) ∧
    J.e (J.r (unitTerm H R W)) = 0 := by
  constructor
  · unfold corr
    rw [map_add, map_sub, J.prod _ R, J.prod _ B, J.prod _ W, map_add, map_sub]
    simp only [map_add, map_mul, map_pow, map_one, J.rp, hb, hh, hr, hw,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), one_pow,
      mul_zero, zero_mul, add_zero, zero_add, one_mul, zero_sub]
  · unfold unitTerm
    simp only [map_mul, map_sub, map_pow, hr, hw, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero]

omit [IsDomain O] in
theorem incompatible {B Z Y W N : O} (hb : J.r B ≠ 0)
    (b0 : J.e (J.r B) = 0) (b1 : J.e (J.d B) ≠ 0)
    (hy : J.e (J.r Y) = -J.e (J.d B)) (hz : J.e (J.r Z) = 0)
    (eq : B^2*Y + J.p * (B*Z) + 4*W^3 = J.p^2 * N) : False := by
  have h := congrArg J.d eq
  rw [map_add, map_add, J.first, J.four, J.cube, add_zero, J.second, J.prod,
    map_pow, pow_two B, J.prod, map_mul] at h
  have h0 : J.r B * J.d Y + 2 * J.d B * J.r Y + J.r Z = 0 := by
    apply mul_left_cancel₀ hb
    linear_combination h
  have hc := congrArg J.e h0
  rw [map_add, map_add, map_mul, map_mul, map_mul, b0, hy, hz, map_zero, map_ofNat,
    zero_mul, zero_add, add_zero] at hc
  exact mul_ne_zero (mul_ne_zero (by decide : (2 : F) ≠ 0) b1) (neg_ne_zero.mpr b1) hc

end Jet

/-- An integral expansion of the equation with minimum valuation minus
one and a unit pair sum at the center is impossible. -/
theorem no_one [ValuationRing K] {J : Jet O K} {A B V N : O}
    (h : Data J A B V N) : False := by
  obtain ⟨H,R,W,hH,hR,hW,hA,hV⟩ := h.lift
  have eq := h.equ
  rw [hA, hV, expand _ _ _ _ _ J.sq,
    show J.p^5 * N = J.p^2 * (J.p^3 * N) by ring] at eq
  have he := mul_left_cancel₀ (pow_ne_zero 2 J.hp) eq
  have hm := congrArg J.r he
  simp only [map_add, map_mul, map_pow, J.rp, zero_pow (by decide : 2 ≠ 0),
    zero_pow (by decide : 3 ≠ 0), zero_mul, add_zero] at hm
  obtain ⟨Y, hY⟩ := (J.ker _).mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero 2 h.hb))
  obtain ⟨hy,hz⟩ := J.center h.b0 hH hR hW
  rw [hY, J.first] at hy
  rw [hY] at he
  apply J.incompatible (W := W) (N := N) h.hb h.b0 h.b1 hy hz
  apply mul_left_cancel₀ J.hp
  linear_combination he

#print axioms Jet.incompatible
#print axioms no_one

end ThreeCubesResearch.WildOne
