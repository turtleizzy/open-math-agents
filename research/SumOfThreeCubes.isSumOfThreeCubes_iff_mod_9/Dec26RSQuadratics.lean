import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Algebra of two tritangent planes and the three quadrics.
The two short grid lifts and the valuation estimates for the quotient
variables are separate inputs in Dec26RSQuadratics.md. -/

namespace ThreeCubesResearch.RaySufficiency.Tritangent

section
variable {L : Type*} [CommRing L]

theorem plane_norm (x y z : L) :
    (x+y+z)^3 - (x^3+y^3+z^3) = 3*(x+y)*(x+z)*(y+z) := by
  ring

theorem plane_subtraction (x y z t w : L) (hw : w^3 = 1) :
    (x+y+w*z-t) - w*(x+y+z-w^2*t) = (1-w)*(x+y) := by
  linear_combination t*hw

/-- The coefficients μ, ν, κ, ρ stand for δ⁻², δ⁻¹, q⁻¹, e⁻².
No division or cancellation of a variable is used. -/
theorem eliminate (s : L →+* L) (A B b D U V μ ν κ ρ w : L)
    (h₁ : μ*s A*s (s A)-ν*B*b = U*D)
    (h₂ : κ*s B*s (s B)-ν*A*b = V*s (s D))
    (h₃ : (1-w)*ρ*D*s D = V*B-w*s (s (U*A))) :
    κ*B*s B*s (s B) - ν*A*B*b -
      w*s (s (μ*A*s A*s (s A) - ν*A*B*b)) =
    (1-w)*(ρ*D*s D*s (s D)) := by
  have e₁ : μ*A*s A*s (s A) - ν*A*B*b = U*A*D := by
    linear_combination A*h₁
  have e₂ : κ*B*s B*s (s B) - ν*A*B*b = V*B*s (s D) := by
    linear_combination B*h₂
  rw [e₁, e₂, map_mul s (U*A) D, map_mul s (s (U*A)) (s D)]
  linear_combination -s (s D)*h₃

theorem scalar_expansion (p r m l h y t w z : L) (hw : w^3 = 1) :
    (p+w*r) - (m+l*z+h*z^2) - w*(y-(m+l*(w^2*z)+h*(w^2*z)^2)) -
      (1-w)*t =
    (p-m-t) + w*(r-y+m+t) + (w^2-1)*h*z^2 := by
  linear_combination (l*z+w^2*h*z^2)*hw

end

/-- The three scalar coefficient equations after clearing denominators
give an exact scaled target. The norm identity is N(M)=s·N(R). -/
theorem scaled {p r m l h s t n : ℤ}
    (h₀ : p-m-t = 0) (h₁ : r-s+m+t = 0) (h₂ : h = 0)
    (norm : m^3+n*l^3+n^2*h^3-3*n*m*l*h = s*(p^2-p*r+r^2)) :
    (-m)^3+p^3+r^3 = n*l^3 := by
  have hs : s = p+r := by omega
  rw [hs, h₂] at norm
  linear_combination -norm

theorem integer_representation {p r m l h s t n : ℤ}
    (h₀ : p-m-t = 0) (h₁ : r-s+m+t = 0) (h₂ : h = 0)
    (norm : m^3+n*l^3+n^2*h^3-3*n*m*l*h = s*(p^2-p*r+r^2))
    (hl : l ≠ 0) (hm : l ∣ m) (hp : l ∣ p) (hr : l ∣ r) :
    ∃ x y z : ℤ, x^3+y^3+z^3 = n := by
  have hs := scaled h₀ h₁ h₂ norm
  obtain ⟨x, rfl⟩ := hm
  obtain ⟨y, rfl⟩ := hp
  obtain ⟨z, rfl⟩ := hr
  refine ⟨-x,y,z,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 3 hl)
  linear_combination hs

/-- After multiplying normalized prime valuations by six, the bound on
the loss upon dividing a plane value by a product of two line factors.
The same estimate works for all three line factors. -/
theorem denominator_loss {d p t x y k : ℤ}
    (h₁ : p ≤ 2*d+3*t) (h₂ : p ≤ 2*d+t+x+y)
    (h₃ : k < t → x = k ∧ y = k) :
    p-t ≤ 2*d+2*k := by
  by_cases h : k < t
  · have := h₃ h
    omega
  · omega

#print axioms plane_norm
#print axioms plane_subtraction
#print axioms eliminate
#print axioms scalar_expansion
#print axioms scaled
#print axioms integer_representation
#print axioms denominator_loss
end ThreeCubesResearch.RaySufficiency.Tritangent
