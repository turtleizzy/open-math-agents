import Dec28BinaryFit

/-! The simultaneous local cube test includes all primes in the growing divisor. -/
namespace ThreeCubesResearch.BinaryRoot

variable {n m q b t r l : ℤ} {p : ℕ} [Fact p.Prime]

theorem not_both {a b : ℤ} (h : IsCoprime a b) (d : (p:ℤ)∣a) :
    (b:ZMod p)≠0 := by
  intro e
  exact (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit
    (h.isUnit_of_dvd' d ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e))

theorem Chart.local_of_dvd (h : Chart n m q b r t) (hp : p≠3)
    (d : (p:ℤ) ∣ m*b*q) (hl : m*b*q ∣ l) : Local p (rem q r l) :=
  local_mark hp ⟨not_both h.unit d,h.marks p Fact.out d⟩
    ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans d hl))

theorem Chart.local_r (h : Chart n m q b r t) (hp : p≠3)
    (d : (p:ℤ) ∣ r) (hl : r ∣ q*l-2) : Local p (rem q r l) := by
  have g := not_both (h.unit.symm.of_isCoprime_of_dvd_right (dvd_mul_left q (m*b))) d
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr d
  have a := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (dvd_trans d hl)
  push_cast at a
  apply local_unit hp (-q) (neg_ne_zero.mpr g)
  simp [rem,binary,basic,z]
  linear_combination -3*(q:ZMod p)^3*a

theorem Chart.three (h : Chart n m q b r t) : ¬3 ∣ q :=
  fun d => h.third (dvd_mul_of_dvd_right d _)

theorem Chart.local_fit (h : Chart n m q b r t) (a : Fit m q b r l)
    (d : (p:ℤ)∣3*(m*b*q)*r) : Local p (rem q r l) := by
  by_cases hp : p=3
  · subst p
    rcases a.2.2 with ⟨hr,hl⟩|⟨hr,hl⟩
    · have eq := (h.small.resolve_right (fun H => hr H.1)).1
      exact local_nine q h.three (at_neg eq hl)
    exact local_nine (-q) (by simpa using h.three) (at_zero hr hl)
  have pr := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  rcases pr.dvd_or_dvd d with d|d
  · rcases pr.dvd_or_dvd d with d|d
    · exact (hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
        (by exact_mod_cast d))).elim
    exact h.local_of_dvd hp d a.1
  exact h.local_r hp d a.2.1

theorem Chart.local_binary (h : Chart n m q b r t) (hn : ¬9 ∣ n)
    (d : (p:ℤ)∣3*(m*b*q)) : Local p (binary q r) := by
  rw [←rem_zero]
  by_cases hp : p=3
  · subst p
    exact local_nine q h.three (at_neg (h.small.resolve_right (fun H => hn H.2)).1 (dvd_zero 9))
  rcases (Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)).dvd_or_dvd d with d|d
  · exact (hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp
      (by exact_mod_cast d))).elim
  exact h.local_of_dvd hp d (dvd_zero _)

#print axioms Chart.local_fit
#print axioms Chart.local_binary

end ThreeCubesResearch.BinaryRoot
