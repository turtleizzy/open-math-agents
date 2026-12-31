import Dec31SHResidue

/-! At most three primes in a sufficiently large band can have prescribed quadratic residues with small lifts at all logarithmically many multiples. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


theorem Band.limit (b : Band T I L Y Z δ D) (row : Row n T)
    (fiber : Fiber n D δ Y Z) (lo : ∀ p ∈ I, R ≤ (p:ℤ)) (r : 1 ≤ R)
    (big : ((L:ℤ)+1)*(2*H)<2^L)
    (size : ∀ V, V=evenPart δ Y Z ∨ V=oddPart Y Z →
      (∀ p ∈ I, 3*sz V*sz (T p) ≤ H) ∧
        (|D| *H+|dot V Y|)^2+|δ| *dot V Z^2 < R^4) : I.card ≤ 3 := by
  by_cases ne : I.Nonempty
  · obtain ⟨V,s,u⟩ := fiber.selector
    obtain ⟨v,g⟩ := size V s
    have h := b.batch s (fun p e => (Seven.dot_le _ _).trans (v p e))
    exact h.limit row ne fiber.irr u big lo r g
  rw [not_nonempty_iff_eq_empty.mp ne]
  decide

/-- A common formula for the necessary number of small multiples. -/
theorem log_room (v : 2*H ≤ m₀^2) :
    ((4*Nat.log 2 m₀+8:ℕ):ℤ)* (2*H) < (2:ℤ)^(4*Nat.log 2 m₀+7) := by
  let l := Nat.log 2 m₀
  have d : m₀ < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) m₀
  have u : l+1 ≤ 2^l := Nat.lt_two_pow_self
  have r : 4*l+8 ≤ 2^(l+3) := by
    rw [pow_add];omega
  have t : (4*l+8)*m₀^2 < 2^(4*l+7) := by
    calc
      _ < 2^(l+3)*(2^(l+1))^2 := Nat.mul_lt_mul_of_le_of_lt r
        (Nat.pow_lt_pow_left d (by decide)) (by positivity)
      _ = 2^(l+3+(l+1)*2) := by rw [←pow_mul,pow_add 2 (l+3)]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left v (by positivity))
    (by exact_mod_cast t)

#print axioms Band.limit
#print axioms log_room

end
end ThreeCubesResearch.Shared
