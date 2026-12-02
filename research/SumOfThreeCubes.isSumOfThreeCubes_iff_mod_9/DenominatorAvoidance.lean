import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Rational representations of 9k with a common denominator coprime to an
arbitrary positive modulus, from the construction in §5 of H. W. Richmond
(1930). The numerators below give an exact identity over the integers. -/

namespace ThreeCubesResearch
namespace DenominatorAvoidance

open SumOfThreeCubes

def normFactor (k s : ℤ) : ℤ := s^6-k*s^3+k^2

theorem richmond_identity (k s : ℤ) :
    IsSumOfThreeCubes ((s^2*normFactor k s)^3*(9*k)) := by
  refine ⟨(s^3+k)*normFactor k s, 3*k*s^6-s^9-k^3, 3*k*s^3*(s^3-k),?_⟩
  unfold normFactor
  ring

private theorem mod_two_norm : ∀ x : ZMod 2, 1-x+x^2 ≠ 0 := by decide

private theorem opposite {k : ℤ} {p : ℕ} (hp : p.Prime)
    (h : (1-(k : ZMod p)+k^2)=0) : (1+(k : ZMod p)+k^2) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  intro e
  have he : 2*(k : ZMod p)=0 := by linear_combination e-h
  rcases mul_eq_zero.mp he with h2 | hk
  · have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2
    have ep := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd
    subst p
    exact mod_two_norm _ h
  · simp [hk] at h

private def parameter (k : ℤ) (m : ℕ) : ℤ :=
  2*(1-k+k^2)^((m+3).factorial)-1

private theorem avoids_prime (k : ℤ) (m p : ℕ) (hp : p.Prime) (hle : p ≤ m+3) :
    let s := parameter k m
    (s : ZMod p) ≠ 0 ∧ ((normFactor k s : ℤ) : ZMod p) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hE : (m+3).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hp2 := hp.two_le
  have hdiv : p-1 ∣ (m+3).factorial := Nat.dvd_factorial (by omega) (by omega)
  dsimp only
  by_cases h : (1-(k : ZMod p)+k^2)=0
  · have hs : ((parameter k m : ℤ) : ZMod p) = -1 := by
      simp [parameter,h,hE]
    constructor
    · rw [hs]; simp
    · have he := opposite hp h
      unfold normFactor
      push_cast
      rw [hs]
      convert he using 1; ring
  · have hpow : (1-(k : ZMod p)+k^2)^((m+3).factorial) = 1 := by
      obtain ⟨j,hj⟩ := hdiv
      rw [hj,pow_mul,ZMod.pow_card_sub_one_eq_one h,one_pow]
    have hs : ((parameter k m : ℤ) : ZMod p) = 1 := by
      unfold parameter
      push_cast
      rw [hpow]
      ring
    constructor
    · rw [hs]; exact one_ne_zero
    · unfold normFactor
      push_cast
      simpa [hs] using h

/-- For every positive modulus there is a positive denominator avoiding all
its primes such that the scaled target is an integral sum of three cubes. -/
theorem choose_parameter (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ s : ℤ, 0 < s^2*normFactor k s ∧ IsCoprime (m : ℤ) (s^2*normFactor k s) := by
  let s := parameter k m
  let D := s^2*normFactor k s
  have hs : s ≠ 0 := by dsimp [s,parameter]; omega
  have hF : 0 < normFactor k s := by
    have h := sq_nonneg (s^3-2*k)
    have hs6 : 0 < s^6 := by simpa [← pow_mul] using pow_pos (sq_pos_of_ne_zero hs) 3
    unfold normFactor
    nlinarith
  refine ⟨s,mul_pos (sq_pos_of_ne_zero hs) hF,?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, Int.natAbs_natCast]
  change m.Coprime D.natAbs
  apply Nat.coprime_of_dvd
  intro p hp hpm hpd
  obtain ⟨hs',hF'⟩ := avoids_prime k m p hp (by have := Nat.le_of_dvd hm hpm; omega)
  have hd : (p : ℤ) ∣ D := Int.natAbs_dvd_natAbs.mp (by simpa using hpd)
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).2 hd
  let : Fact p.Prime := ⟨hp⟩
  change ((s^2*normFactor k s : ℤ) : ZMod p)=0 at he
  rw [Int.cast_mul,Int.cast_pow] at he
  exact mul_ne_zero (pow_ne_zero 2 hs') hF' he


theorem avoid (k : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ D : ℤ, 0 < D ∧ IsCoprime (m : ℤ) D ∧ IsSumOfThreeCubes (D^3*(9*k)) := by
  obtain ⟨s,hpos,hcop⟩ := choose_parameter k m hm
  exact ⟨_,hpos,hcop,richmond_identity k s⟩

/-- Even at targets outside 9ℤ, the factor 3 in the common denominator
can always be limited to the first power. -/
theorem avoid_except_three (n : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ D : ℤ, 0 < D ∧ IsCoprime (3*(m : ℤ)) D ∧
      IsSumOfThreeCubes ((3*D)^3*n) := by
  obtain ⟨D,hD,hmD,h⟩ := avoid (3*n) (3*m) (by omega)
  refine ⟨D,hD,by simpa using hmD,?_⟩
  convert h using 1
  ring

end DenominatorAvoidance
end ThreeCubesResearch
