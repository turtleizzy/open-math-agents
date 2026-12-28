import Mathlib

/-! Coordinates for the two-division curve of a reciprocal family. -/

namespace ThreeCubesResearch.IDReciprocalChart

theorem cubic {k : Type*} [CommRing k] (X S N : k)
    (h : N = S^3 - 6*X*(X-S)^2) :
    let a := -(S-X)^2
    36 * a^3 + (6*S*a + S^3 - N)^2 = 0 := by
  dsimp
  rw [h]
  ring

theorem chart {k : Type*} [Field k] {X z t a b : k} (hx : X ≠ 0) (hz : z*X=t)
    (he : X*(X-t*a)*(X-b*t*a)=t^2) :
    t*(1-z*a)*(1-b*z*a)=z^3 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hx)
  rw [← hz] at he ⊢
  linear_combination z * he

theorem translation {k : Type*} [Field k] [CharP k 3] (X Y : k) :
    (X+Y)^3-Y^2*(X+Y)=X^3-Y^2*X := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [add_pow_char X Y 3]
  ring

#print axioms cubic
#print axioms chart
#print axioms translation

end ThreeCubesResearch.IDReciprocalChart
