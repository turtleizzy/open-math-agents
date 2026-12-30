import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-! Three coefficient identities cannot vanish together in the large characteristics. -/
namespace ThreeCubesResearch.QC

namespace Line

def comb {R : Type*} [CommRing R] (a b c : ℕ → R) (i : ℕ) := a i + b i + c i

def span4 {R : Type*} [CommRing R] (f : ℕ → R) (i : ℕ) :=
  f (i+3)+2*f (i+2)+2*f (i+1)+f i

set_option maxHeartbeats 1200000 in
theorem moment {R : Type*} [CommRing R] (a b c : ℕ → R)
    (ha : ∀ j : ℕ, j ≤ 5 → 3*(j+1:R)*a (j+1)+(3*j+2)*a j=0)
    (hb : ∀ j : ℕ, j ≤ 5 → 3*(j+1:R)*b (j+1)+(3*j+1)*b j=0)
    (hc : ∀ j : ℕ, j ≤ 5 → (3*j+2:R)*c (j+1)+(3*j+1)*c j=0)
    (h1 : span4 (comb a b c) 1=0)
    (h2 : span4 (comb a b c) 2=0)
    (h3 : span4 (comb a b c) 3=0) :
    82880*a 0=0 := by
  unfold span4 comb at h1 h2 h3
  linear_combination
    41440*ha 0 (by decide) - 5189100*ha 1 (by decide) -
    19122705*ha 2 (by decide) - 24491565*ha 3 (by decide) -
    17622360*ha 4 (by decide) - 6940080*ha 5 (by decide) -
    6455295*hb 1 (by decide) - 20769210*hb 2 (by decide) -
    25458867*hb 3 (by decide) - 18085032*hb 4 (by decide) -
    6940080*hb 5 (by decide) - 6455295*hc 1 (by decide) -
    21691395*hc 2 (by decide) - 26798040*hc 3 (by decide) -
    18910260*hc 4 (by decide) - 7348320*hc 5 (by decide) +
    25821180*h1 + 132473880*h2 + 124921440*h3

#print axioms moment

end Line

end ThreeCubesResearch.QC
