import Dec27TransferBad

/-! Seven consecutive arguments suffice to avoid a prime outside the small set. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

theorem avoid {p : ℕ} (hp : p.Prime) (gt : 6<p) (b y : ℤ) (B : Eis) :
    ∃ x : ℤ, ¬ (p:ℤ) ∣ (D b ⟨x,y⟩ B).norm := by
  by_contra! h
  have : Fact p.Prime := ⟨hp⟩
  have e (x : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (h x)
  simp only [norm_formula,real_D,imag_D] at e
  push_cast at e
  have m : (720:ZMod p)=0 := by
    linear_combination e 6-6*e 5+15*e 4-20*e 3+15*e 2-6*e 1+e 0
  have h5 : (5:ZMod p)≠0 := by
    intro e5
    have hn : p∣5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using e5)
    have := Nat.le_of_dvd (by decide) hn
    omega
  obtain ⟨h2,h3⟩ := CRSplit.prime_two_three hp (by omega)
  rw [show (720:ZMod p)=2^4*3^2*5 by ring] at m
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)) h5 m

#print axioms avoid

end ThreeCubesResearch.ResidualTransfer
