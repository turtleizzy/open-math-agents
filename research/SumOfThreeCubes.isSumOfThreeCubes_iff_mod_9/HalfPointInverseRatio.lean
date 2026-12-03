import Mathlib

/-! None of the three coordinates of the given denominator-two point at
114 passes the rational inverse-ratio quartic. -/
namespace ThreeCubesResearch.HalfPointInverseRatio

def form {R : Type*} [CommRing R] (c u v : R) : R :=
  2*u^4 + 2*c*u^3*v - 456*u*v^3 - 114*c*v^4

private theorem lift_obstruction (p : ℕ) [NeZero p] [Nontrivial (ZMod p)] (c : ℤ)
    (localTest : ∀ u v : ZMod p, form (c : ZMod p) u v = 0 → u = 0 ∧ v = 0)
    (t : ℚ) : form (c:ℚ) t 1 ≠ 0 := by
  intro root
  have den : (t.den:ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have relQ : form (c:ℚ) t.num t.den = 0 := by
    have scaled : form (c:ℚ) (t.num:ℚ) t.den =
        (t.den:ℚ)^4 * form (c:ℚ) ((t.num:ℚ)/t.den) 1 := by
      unfold form
      field_simp
    rw [scaled, Rat.num_div_den t, root, mul_zero]
  have relZ : form c t.num (t.den:ℤ) = 0 := by
    unfold form at relQ ⊢
    exact_mod_cast relQ
  obtain ⟨a,b,bez⟩ := t.isCoprime_num_den
  have relp := congrArg (Int.castRingHom (ZMod p)) relZ
  have bezp := congrArg (Int.castRingHom (ZMod p)) bez
  simp [form] at relp
  have h := localTest t.num t.den (by simpa [form] using relp)
  simp only [map_add, map_mul, map_one, Int.coe_castRingHom, Int.cast_natCast,
    h.1, h.2, mul_zero, zero_add] at bezp
  exact zero_ne_one bezp

theorem three_coordinates (t : ℚ) :
    form 55956937 t 1 ≠ 0 ∧ form (-14232281) t 1 ≠ 0 ∧ form (-55648340) t 1 ≠ 0 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · exact lift_obstruction 5 55956937 (by decide) t
  constructor
  · exact lift_obstruction 5 (-14232281) (by decide) t
  · exact lift_obstruction 7 (-55648340) (by decide) t

#print axioms three_coordinates
end ThreeCubesResearch.HalfPointInverseRatio
