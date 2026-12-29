import Dec29WildOneJet

/-! The leading and first-order cusp equations at a minimum of minus one. -/
namespace ThreeCubesResearch.WildOne

local notation "F" => ZMod 3
variable {O K : Type*} [CommRing O] [CommRing K] [IsDomain K] [CharP K 3]

def scaled (p a b q : O) : O :=
  4 * (a^2*b + q^3) + p^2 * (-b^3 + 4*b^2*q - 4*b*q^2)

structure Data (J : Jet O K) (A B V N : O) : Prop where
  equ : scaled J.p A B V = J.p^5 * N
  ha : J.r A ≠ 0
  hb : J.r B ≠ 0
  a3 : ∃ u v, A = J.p^3 * u + J.x * v
  b0 : J.e (J.r B) = 0
  a1 : J.e (J.d A) = 0
  b1 : J.e (J.d B) ≠ 0
  v1 : J.e (J.d V) = 0

namespace Data

variable {J : Jet O K} {A B V N : O}

theorem first_pair (h : Data J A B V N) :
    (J.r A)^2 * J.r B + (J.r V)^3 = 0 ∧ J.r A * J.d B = J.d A * J.r B := by
  have he := h.equ
  unfold scaled at he
  have eq := congrArg J.r he
  have hd := congrArg J.d he
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  have h4 : (4 : K) = 1 := by linear_combination h3
  constructor
  · simpa only [map_add, map_mul, map_pow, J.rp, map_ofNat, h4,
      one_mul, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 5 ≠ 0),
      zero_mul, add_zero] using eq
  · rw [map_add, J.four, J.second, add_zero, map_add, J.cube, add_zero,
      J.prod, map_pow, pow_two A, J.prod] at hd
    have hz : J.d (J.p^5 * N) = 0 := by
      rw [show J.p^5 * N = J.p^2 * (J.p^3*N) by ring, J.second]
    rw [hz] at hd
    apply mul_left_cancel₀ h.ha
    linear_combination hd - J.r A * J.d A * J.r B * h3

/-- A simultaneous root of the cusp data in the residue valuation ring. -/
theorem direction [ValuationRing K] (h : Data J A B V N) :
    ∃ z : K, J.e z = 0 ∧ J.r A = z^3 * J.r B ∧
      J.r V = -z^2 * J.r B ∧ J.d A = z^3 * J.d B := by
  obtain ⟨eq, hd⟩ := h.first_pair
  have hq : J.r V ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 3 ≠ 0), add_zero] at eq
    exact mul_ne_zero (pow_ne_zero 2 h.ha) h.hb eq
  have dv : J.r V ∣ J.r A := by
    rcases ValuationRing.dvd_total (J.r V) (J.r A) with hq | ⟨u, hu⟩
    · exact hq
    rw [hu] at eq
    have hb : J.r B = -J.r A * u^3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 h.ha)
      linear_combination eq
    rw [hb] at hd
    have hb1 : J.d B = -J.d A * u^3 := by
      apply mul_left_cancel₀ h.ha
      linear_combination hd
    apply False.elim
    apply h.b1
    rw [hb1, map_mul, map_neg, h.a1, neg_zero, zero_mul]
  obtain ⟨t, ht⟩ := dv
  let z := -t
  have hv : J.r V = -z^2 * J.r B := by
    rw [ht] at eq
    apply mul_left_cancel₀ (pow_ne_zero 2 hq)
    unfold z
    linear_combination eq
  have ha : J.r A = z^3 * J.r B := by
    rw [ht, hv]
    unfold z
    ring
  rw [ha] at hd
  have h1 : J.d A = z^3 * J.d B := by
    apply mul_right_cancel₀ h.hb
    linear_combination -hd
  have he := h.a1
  rw [h1, map_mul, map_pow] at he
  exact ⟨z, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_right h.b1), ha, hv, h1⟩

end Data

#print axioms Data.direction

end ThreeCubesResearch.WildOne
