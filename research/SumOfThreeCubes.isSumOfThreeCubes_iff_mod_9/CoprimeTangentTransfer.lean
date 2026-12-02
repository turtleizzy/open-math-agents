import TangentPencil

/-! # A quartic tangent map that clears a prescribed denominator

The two disjoint pairs of coordinates give two rational tangent directions at
the same point. The common cubic factor in the raw tangent construction can
be removed before specialization. The resulting denominator has only one
term modulo the starting denominator.
-/

namespace ThreeCubesResearch.CoprimeTangentTransfer

open CubicPath TangentPencil

variable {R : Type*} [CommRing R]

def direction (n a b c d s t : R) : Point R :=
  ![s * b ^ 2, -s * a ^ 2, t * n * d ^ 2, t * c ^ 2]

def sigma (n a b c d s t : R) : R :=
  (b ^ 3 - a ^ 3) * s ^ 3 + n * (c ^ 3 + n * d ^ 3) * t ^ 3

def tau (n a b c d s t : R) : R := a * b * s ^ 2 + n * d * c * t ^ 2

def move (n a b c d s t : R) : Point R := fun i =>
  sigma n a b c d s t * (![a,b,c,d] : Point R) i -
    3 * tau n a b c d s t * direction n a b c d s t i

theorem tangent_condition (n a b c d s t : R) :
    mix n ![a,b,c,d] (direction n a b c d s t) = 0 := by
  simp [mix, direction]
  ring

private theorem polar_factor {n a b c d : R} (h : a ^ 3 + b ^ 3 + c ^ 3 = n * d ^ 3)
    (s t : R) :
    mix n (direction n a b c d s t) ![a,b,c,d] = (a ^ 3 + b ^ 3) * tau n a b c d s t := by
  simp [mix, direction, tau]
  linear_combination -(n * d * c * t ^ 2) * h

private theorem cubic_factor {n a b c d : R} (h : a ^ 3 + b ^ 3 + c ^ 3 = n * d ^ 3)
    (s t : R) :
    surface n (direction n a b c d s t) = (a ^ 3 + b ^ 3) * sigma n a b c d s t := by
  simp [surface, direction, sigma]
  linear_combination -(n * (c ^ 3 + n * d ^ 3) * t ^ 3) * h

theorem raw_tangent {n a b c d : R} (h : a ^ 3 + b ^ 3 + c ^ 3 = n * d ^ 3) (s t : R) :
    third n ![a,b,c,d] (direction n a b c d s t) =
      scale (a ^ 3 + b ^ 3) (move n a b c d s t) := by
  funext i
  simp only [third, cubic_factor h, polar_factor h, scale, move]
  ring

private theorem factored_tangent {n g h k : R} {P V : Point R} (hp : On n P)
    (lin : mix n P V = 0) (quad : mix n V P = g * k) (cub : surface n V = g * h) :
    On n (fun i => h * P i - 3 * k * V i) := by
  unfold On at hp ⊢
  unfold mix at lin quad
  unfold surface at cub
  linear_combination h ^ 3 * hp - 9 * h ^ 2 * k * lin + 27 * h * k ^ 2 * quad - 27 * k ^ 3 * cub

theorem move_on {n a b c d : R} (h : a ^ 3 + b ^ 3 + c ^ 3 = n * d ^ 3) (s t : R) :
    On n (move n a b c d s t) :=
  factored_tangent (P := ![a,b,c,d]) (by simpa [On] using h)
    (tangent_condition n a b c d s t) (polar_factor h s t) (cubic_factor h s t)

theorem denominator (n a b c d s t : R) :
    move n a b c d s t 3 =
      d * ((b ^ 3 - a ^ 3) * s ^ 3 + n * (n * d ^ 3 - 2 * c ^ 3) * t ^ 3)
        - 3 * a * b * c ^ 2 * s ^ 2 * t := by
  simp [move, direction, sigma, tau]
  ring

theorem denominator_coprime (n a b c d s t : R) (h : IsCoprime d (3 * a * b * c ^ 2 * s ^ 2 * t)) :
    IsCoprime d (move n a b c d s t 3) := by
  rw [denominator]
  obtain ⟨x, y, be⟩ := h
  refine ⟨x + y * ((b ^ 3 - a ^ 3) * s ^ 3 + n * (n * d ^ 3 - 2 * c ^ 3) * t ^ 3), -y, ?_⟩
  linear_combination be

/-- The parameter choice (1,1) removes every starting denominator prime simultaneously. -/
theorem explicit_transfer {n a b c d : ℤ} (h : a ^ 3 + b ^ 3 + c ^ 3 = n * d ^ 3)
    (dlarge : 1 < d) (h3 : IsCoprime d 3) (ha : IsCoprime d a)
    (hb : IsCoprime d b) (hc : IsCoprime d c) :
    let W := move n a b c d 1 1
    On n W ∧ IsCoprime d (W 3) ∧ W 3 ≠ 0 := by
  intro W
  have prod : IsCoprime d (3 * a * b * c ^ 2 * (1 : ℤ) ^ 2 * 1) := by
    simpa using ((h3.mul_right ha).mul_right hb).mul_right (hc.pow_right (n := 2))
  have cop : IsCoprime d (W 3) := denominator_coprime _ _ _ _ _ _ _ prod
  refine ⟨move_on h 1 1, cop, fun e => ?_⟩
  have hu : IsUnit d := (e ▸ cop : IsCoprime d (0 : ℤ)).isUnit_of_dvd (dvd_zero _)
  rcases Int.isUnit_iff.mp hu with u | u <;> omega

#print axioms raw_tangent
#print axioms move_on
#print axioms denominator
#print axioms denominator_coprime
#print axioms explicit_transfer

end ThreeCubesResearch.CoprimeTangentTransfer
