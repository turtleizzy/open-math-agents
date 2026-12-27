import Dec27TransferArchGap

/-! Among three square roots of the same unit at an odd prime power, two agree. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {p x y z : ℤ} {k : ℕ}

theorem equal_square_unit (pr : Prime p) (nt : ¬p∣2) (ux : ¬p∣x)
    (e : x^2 ≡ y^2 [ZMOD p^k]) : p^k∣x-y ∨ p^k∣x+y := by
  have h := e.symm.dvd
  rw [show x^2-y^2=(x-y)*(x+y) by ring] at h
  by_cases hd : p∣x-y
  · have ne : ¬p∣x+y := by
      intro hs
      have hw : p∣2*x := by rw [show 2*x=(x-y)+(x+y) by ring];exact dvd_add hd hs
      exact ux ((pr.dvd_or_dvd hw).resolve_left nt)
    exact Or.inl ((pr.coprime_iff_not_dvd.mpr ne).pow_left.dvd_of_dvd_mul_right h)
  exact Or.inr ((pr.coprime_iff_not_dvd.mpr hd).pow_left.dvd_of_dvd_mul_left h)

theorem three_square_unit (pr : Prime p) (nt : ¬p∣2) (ux : ¬p∣x)
    (e : x^2 ≡ y^2 [ZMOD p^k]) (f : x^2 ≡ z^2 [ZMOD p^k]) :
    p^k∣x-y ∨ p^k∣x-z ∨ p^k∣y-z := by
  rcases equal_square_unit pr nt ux e with h|h
  · exact .inl h
  rcases equal_square_unit pr nt ux f with t|t
  · exact .inr (.inl t)
  exact .inr (.inr (by rw [show y-z=(x+y)-(x+z) by ring];exact dvd_sub h t))

#print axioms three_square_unit

end ThreeCubesResearch.ResidualTransfer
