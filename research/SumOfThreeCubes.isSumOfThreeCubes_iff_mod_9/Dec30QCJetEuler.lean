import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination

/-! The valuation derivative and the two leading divisibilities in characteristic three. -/
namespace ThreeCubesResearch.QC

namespace Jet

variable {R : Type*} [CommRing R]

theorem euler (E : R →+ R) (hp : ∀ f g, E (f*g) = E f * g + f * E g)
    (h₃ : (3:R) = 0) (M P Q u c : R) (hu : E u = u) (hc : E c = 0) :
    E (Q^3 + u * (P*M^2 - P^3 - c)) =
    u * (M * ((P+E P)*M + 2*P*E M) - (P^3+c)) := by
  have cub (a : R) : E (a^3) = 0 := by
    rw [pow_succ,pow_two,hp,hp]
    linear_combination a^2 * E a * h₃
  rw [map_add,cub,hp,hu,map_sub,map_sub,cub,hc,hp,pow_two,hp]
  ring

theorem first_coprime (M P c : R) (hc : IsUnit c) (hd : M ∣ P^3 + c) :
    IsCoprime M P := by
  obtain ⟨g,hg⟩ := hd
  obtain ⟨d,hd⟩ := hc.exists_right_inv
  refine ⟨g*d,-P^2*d,?_⟩
  linear_combination hd - d*hg

theorem distinct_zero {K : Type*} [Field K] (M P : Polynomial K) (a : K)
    (hd : M ∣ P^3) (hm : M.eval a = 0) : P.eval a = 0 := by
  obtain ⟨g,hg⟩ := hd
  have h := congrArg (Polynomial.eval a) hg
  simpa [hm] using h

#print axioms euler
#print axioms first_coprime
#print axioms distinct_zero

end Jet

end ThreeCubesResearch.QC
