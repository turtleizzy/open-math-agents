import Dec31SHLimit

/-! The finite obstruction to four primes with the same quadratic prescription and small lifts on logarithmically many multiples. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


theorem atMostThree (row : Row n T) (fiber : Fiber n D δ Y Z)
    (primes : ∀ p ∈ I, p.Prime) (lo : ∀ p ∈ I, m₀ ≤ p) (pos : 0 < m₀)
    (lift : ∀ p ∈ I, Small T p (4*Nat.log 2 m₀+7) (evenPart δ Y Z) (oddPart Y Z) δ)
    (red : ∀ p ∈ I, Reduces p D δ Y Z (T p))
    (room : 2*H ≤ (m₀:ℤ)^2)
    (size : ∀ V, V=evenPart δ Y Z ∨ V=oddPart Y Z →
      (∀ p ∈ I, 3*sz V*sz (T p) ≤ H) ∧
        (|D| *H+|dot V Y|)^2+|δ| *dot V Z^2 < (m₀:ℤ)^4) : I.card ≤ 3 := by
  have b : Band T I (4*Nat.log 2 m₀+7) Y Z δ D := ⟨primes,lift,red⟩
  apply b.limit row fiber (R:=(m₀:ℤ)) (fun p e => by exact_mod_cast lo p e)
    (by exact_mod_cast pos) _ size
  rw [←Nat.cast_succ]
  exact log_room room

#print axioms pole
#print axioms atMostThree

end
end ThreeCubesResearch.Shared
