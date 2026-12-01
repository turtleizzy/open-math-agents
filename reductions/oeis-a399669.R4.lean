import OMAStatements.S_oeis_a399669

/-! Split the conjecture after its first one hundred million required indices. -/
namespace OMA.R_oeis_a399669_R4

def H1 : Prop := ∀ n : ℕ, 105<n → n≤100000105 →
  ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime

def H2 : Prop := ∀ n : ℕ, 100000105<n →
  ∃ p : ℕ, p.Prime ∧ p<2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399669.main := by
  intro early late n hn
  by_cases h : n≤100000105
  · exact early n hn h
  · exact late n (by omega)

end OMA.R_oeis_a399669_R4
