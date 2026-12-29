import Dec29WildStopOuter

/-! Two successive coefficients on a ramified disc and evaluation at its center. -/
namespace ThreeCubesResearch.WildOne

local notation "F" => ZMod 3
variable {O K : Type*} [CommRing O] [CommRing K]

/-- The intended rings are power series over integers with p²=3 and
over the field with three elements. The indeterminate x records the
location on the disc. The two maps r and d take the digits at 1 and p. -/
structure Jet (O K : Type*) [CommRing O] [CommRing K] where
  p : O
  hp : p ≠ 0
  sq : p^2 = 3
  r : O →+* K
  surj : Function.Surjective r
  ker : ∀ u, r u = 0 ↔ p ∣ u
  d : O →+ K
  prod : ∀ u v, d (u*v) = r u * d v + d u * r v
  dp : d p = 1
  e : K →+* F
  x : O
  hx : r x ≠ 0
  ex : e (r x) = 0
  zero : ∀ u, e (r u) = 0 → ∃ s t : O, u = p*s + x*t

namespace Jet
variable (J : Jet O K)

@[simp] theorem rp : J.r J.p = 0 := (J.ker J.p).mpr dvd_rfl

@[simp] theorem first (a : O) : J.d (J.p * a) = J.r a := by
  rw [J.prod, J.rp, J.dp, zero_mul, one_mul, zero_add]

@[simp] theorem second (a : O) : J.d (J.p^2 * a) = 0 := by
  rw [pow_two, mul_assoc, J.first, map_mul, J.rp, zero_mul]

theorem four [CharP K 3] (a : O) : J.d (4*a) = J.d a := by
  rw [show (4 : O)*a = a+a+a+a by ring]
  simp only [map_add]
  have h : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  linear_combination J.d a * h

theorem cube [CharP K 3] (a : O) : J.d (a^3) = 0 := by
  rw [pow_succ, pow_two, J.prod, J.prod, map_mul]
  have h : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  linear_combination (J.r a)^2 * J.d a * h

theorem lift_two {a : O} (h : J.r a = 0) (g : J.d a = 0) : J.p^2 ∣ a := by
  obtain ⟨v, rfl⟩ := (J.ker _).mp h
  rw [J.first] at g
  rw [pow_two]
  exact mul_dvd_mul dvd_rfl ((J.ker _).mp g)

variable [IsDomain O] [IsDomain K]

theorem remove_at_center {a u v : O} (eq : J.p * a = J.p * u + J.x * v) :
    ∃ b : O, a = u + J.x * b := by
  have h := congrArg J.r eq
  rw [map_add, map_mul, map_mul, map_mul, J.rp, zero_mul, zero_mul, zero_add] at h
  obtain ⟨b, hb⟩ := (J.ker _).mp ((mul_eq_zero.mp h.symm).resolve_left J.hx)
  refine ⟨b, mul_left_cancel₀ J.hp ?_⟩
  rw [eq, hb]
  ring

theorem third {a u v : O} (eq : J.p^2 * a = J.p^3 * u + J.x * v) :
    J.e (J.r a) = 0 := by
  rw [pow_succ' J.p 2, pow_two J.p, mul_assoc, mul_assoc] at eq
  obtain ⟨b, hb⟩ := J.remove_at_center eq
  rw [mul_assoc] at hb
  obtain ⟨w, hw⟩ := J.remove_at_center hb
  rw [hw]
  simp only [map_add, map_mul, J.rp, J.ex, map_zero, zero_mul, add_zero]

end Jet

#print axioms Jet.third

end ThreeCubesResearch.WildOne
