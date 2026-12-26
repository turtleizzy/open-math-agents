import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

/-! Coefficient comparison for a cubic pencil through a rational boundary flex.
All coordinates are rational. -/
namespace ThreeCubesResearch.RankLine

private theorem coeff {A B C D E F G : ℚ}
    (h : ∀ t : ℚ, A*t^6+B*t^5+C*t^4+D*t^3+E*t^2+F*t+G=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ E=0 ∧ F=0 ∧ G=0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [h 0,h 1,h (-1),h 2,h (-2),h 3,h (-3)]

def Eqn (α β g k a b c p q r u v : ℚ) : Prop :=
  ∀ t : ℚ, α*(a*t^2+b*t+c)^3-β*(p*t^2+q*t+r)^3 =
    g*(t^3+u*t+v)^2+k

theorem equations {α β g k a b c p q r u v : ℚ}
    (h : Eqn α β g k a b c p q r u v) :
    α*a^3-β*p^3-g=0 ∧
    3*α*a^2*b-3*β*p^2*q=0 ∧
    3*α*(a^2*c+a*b^2)-3*β*(p^2*r+p*q^2)-2*g*u=0 ∧
    α*(6*a*b*c+b^3)-β*(6*p*q*r+q^3)-2*g*v=0 ∧
    3*α*(a*c^2+b^2*c)-3*β*(p*r^2+q^2*r)-g*u^2=0 ∧
    3*α*b*c^2-3*β*q*r^2-2*g*u*v=0 ∧
    α*c^3-β*r^3-g*v^2-k=0 := by
  apply coeff
  intro t
  linear_combination h t

theorem Eqn.swap {α β g k a b c p q r u v : ℚ}
    (h : Eqn α β g k a b c p q r u v) : Eqn β α (-g) (-k) p q r a b c u v := by
  intro t
  linear_combination -h t

end ThreeCubesResearch.RankLine
