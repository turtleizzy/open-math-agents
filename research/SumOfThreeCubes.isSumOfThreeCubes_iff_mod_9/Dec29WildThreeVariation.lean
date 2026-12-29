import Dec29WildThreeExample

/-! The quotient by the eleventh power varies even modulo the uniformizer. -/
namespace ThreeCubesResearch.WildThree

variable {S : Type*} [CommRing S]

theorem eval_one (p : S) (hp : p^2 = 3) :
    first p 1 ^ 3 + second p 1 ^ 3 + third p 1 ^ 3 =
      p^11 * (-81528623205696) := by
  have h1 : first p 1 ^ 3 + second p 1 ^ 3 + third p 1 ^ 3 =
      2*p^3 * form (a 1) (b 1) (v 1) := by
    unfold first second third form
    linear_combination -8*p*(a 1)^2*b 1*hp
  have h8 : p^8 = 81 := by
    rw [show (8 : ℕ) = 2*4 by decide, pow_mul, hp]
    ring
  have he : form (a (1:S)) (b 1) (v 1) = -3301909239830688 := by
    unfold form a b v A V B E y r h L M K f
    ring
  rw [h1, he, show (11 : ℕ) = 3+8 by decide, pow_add p 3 8, h8]
  ring

theorem eval_zero (p : S) (hp : p^2 = 3) :
    first p 0 ^ 3 + second p 0 ^ 3 + third p 0 ^ 3 = p^11 * (-2) := by
  obtain ⟨h₁,h₂,h₃⟩ := values p hp
  rw [h₁,h₂,h₃]
  linear_combination 2*p^9*hp

/-- These quotient residues are different in the field with three elements. -/
theorem residues :
    (-81528623205696 : ZMod 3) = 0 ∧ (-2 : ZMod 3) = 1 := by decide

#print axioms eval_one
#print axioms eval_zero
#print axioms residues

end ThreeCubesResearch.WildThree
