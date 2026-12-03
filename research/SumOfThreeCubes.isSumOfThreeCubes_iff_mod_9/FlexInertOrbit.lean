import Mathlib

/-! Equations of the fixed twist used by the two-generator argument, and
existence of a good coordinate on the unit-total residue locus. -/
namespace ThreeCubesResearch.FlexInertOrbit

theorem marked_section {R : Type*} [CommRing R] (t : R) :
    (-36*(1+2*t))^2=(12*(1+t))^3-432*(1+4*t^3) := by ring

theorem fixed_twist {K : Type*} [Field K] (t w : K) (hw : w≠0)
    (cover : w^6=1+4*t^3) :
    (-36*(1+2*t)/w^3)^2=(12*(1+t)/w^2)^3-432 := by
  field_simp
  linear_combination marked_section t + 432*cover

theorem good_coordinate {K : Type*} [Field K] (a b c k : K)
    (two : (2:K)≠0) (three : (3:K)≠0) (sum : a+b+c=1)
    (bad : (1-k)^3+4*k^3=0) :
    (a≠1 ∧ a≠k) ∨ (b≠1 ∧ b≠k) ∨ (c≠1 ∧ c≠k) := by
  have single : (3:K)≠1 := fun h => two (by linear_combination h)
  have once : 2+k≠1 := by
    intro eq
    have ek : k=-1 := by linear_combination eq
    rw [ek] at bad
    exact (pow_ne_zero 2 two) (by linear_combination bad)
  have twice : 1+2*k≠1 := by
    intro eq
    have ek : k=0 := (mul_eq_zero.mp (by linear_combination eq : 2*k=0)).resolve_left two
    simp [ek] at bad
  have thrice : 3*k≠1 := by
    intro eq
    apply (mul_ne_zero three (pow_ne_zero 2 two))
    linear_combination 27*bad - (27*k^2+36*k-15)*eq
  by_contra! h
  obtain ⟨ha,hb,hc⟩ := h
  have ha' : a=1 ∨ a=k := or_iff_not_imp_left.2 ha
  have hb' : b=1 ∨ b=k := or_iff_not_imp_left.2 hb
  have hc' : c=1 ∨ c=k := or_iff_not_imp_left.2 hc
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    rcases hc' with rfl | rfl <;>
    first | exact single (by linear_combination sum) | exact once (by linear_combination sum) |
      exact twice (by linear_combination sum) | exact thrice (by linear_combination sum)

#print axioms marked_section
#print axioms fixed_twist
#print axioms good_coordinate
end ThreeCubesResearch.FlexInertOrbit
