import MainTermMillion

/-! The finite result removes the interval through one million from the
publicly catalogued elementary short-divisor Goldbach main-term problem. -/
namespace OMA.GoldbachMainTerm

theorem project_main_term_of_remaining
    (h : ∀ n : ℕ, 1000000 < n → Even n → mainStatement n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := by
  intro n hn he
  rcases le_or_gt n 1000000 with hN | hN
  · exact main_term_through_million hn hN he
  · exact h n hN he

#print axioms project_main_term_of_remaining
end OMA.GoldbachMainTerm
