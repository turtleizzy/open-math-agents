import Dec28MarkedCube

/-! The denominator splits into the odd large-prime part and a possible factor four. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid ResidualTransfer CRSplit

variable {n k C D t : ℤ} {P M : ℕ} {U : Vec ℤ}

theorem Seed.support (s : Seed n P k C D U) (r : Range n P M) :
    0<k^3-n ∧ k^3-n∣D ∧ IsCoprime (k^3-n) (4*(M:ℤ)) := by
  have h := s.safe.big
  have h₁ := abs_nonneg n
  have h₂ := le_abs_self n
  have p : 1≤k := by omega
  have e : k≤k^3 := by simpa using pow_le_pow_right₀ p (by decide : 1≤3)
  refine ⟨by omega,?_,?_⟩
  · by_cases b : n%2=0
    · rw [(s.even_data b).1];exact dvd_mul_left ..
    rw [(s.odd_data b).1]
  have cp : IsCoprime (k^3-n) 4 := by simpa using s.chart.split.two.pow_right (n:=2)
  refine cp.mul_right (coprime_of_prime ?_)
  intro p pp pd pm
  have le := (r.primes pp).mp pm
  exact ((s.safe.mark.support p pp pd).2.elim (fun h => h.not_ge le) pp.not_dvd_one)

theorem Seed.combine (s : Seed n P k C D U) (h : BaseResidue n P t)
    (d : k^3-n ∣ C+3*(A n C D*t)^2) : D ∣ C+3*(A n C D*t)^2 := by
  by_cases hn : n%2=0
  · apply dvd_trans (dvd_of_eq (s.even_data hn).1)
    have cp : IsCoprime 4 (k^3-n) := by simpa using s.chart.split.two.symm.pow_left (m:=2)
    exact cp.mul_dvd (((s.eight hn h).1.of_dvd (by decide : (4:ℤ)∣8)).dvd_iff.mpr dvd_rfl) d
  exact dvd_trans (dvd_of_eq (s.odd_data hn).1) d

#print axioms Seed.support
#print axioms Seed.combine

end ThreeCubesResearch.CubicBalance
