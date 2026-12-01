import MainTermHundredMillion

/-! The hundred-million finite theorem leaves only the larger-input tail in
the public Goldbach short-divisor main-term statement. -/

namespace OMA.GoldbachMainTerm
theorem project_main_term_of_hundred_million_tail
    (h : ∀ n : ℕ, 100000000 < n → Even n → mainStatement n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := by
  intro n hn he
  rcases le_or_gt n 100000000 with hN | hN
  · exact main_term_through_hundred_million hn hN he
  · exact h n hN he

#print axioms project_main_term_of_hundred_million_tail
end OMA.GoldbachMainTerm
