import Dec30QCSftUnits

/-! Scalar lifting including primes of arbitrary multiplicity in the target. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

def co (n b k : ℤ) := (1+n^2*b^3)*(k+1)

theorem Rule.diagonal (c : Rule n b k) : G k 1 1 = n*co n b k := by
  rw [diag,c.eq]
  unfold co
  ring

theorem co_dvd (dn : m ∣ n) (dk : m ∣ k) : m ∣ 1-co n b k := by
  obtain ⟨a,rfl⟩ := dn
  obtain ⟨d,rfl⟩ := dk
  exact ⟨-d-m*a^2*b^3*(m*d+1),by unfold co; ring⟩

theorem Rule.nonunit (c : Rule n b k) (hp : p.Prime) (h3 : p ≠ 3)
    (hn : (p:ℤ) ∣ n) (e : ℕ) : Represents (C k) n (p^e) := by
  have h : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have h₃ : ¬ (p:ℤ) ∣ 3 := by
    intro q
    exact h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (by exact_mod_cast q))
  have hk : (p:ℤ) ∣ k := (h.dvd_or_dvd
    (show (p:ℤ) ∣ 3*k by rw [c.eq]; exact dvd_mul_of_dvd_left hn _)).resolve_left h₃
  have v := co_dvd (b:=b) hn hk
  obtain ⟨w,_,t⟩ := CubicResidueLifts.away_three hp h3
    (transfer_coprime isCoprime_one_right v) v e
  refine ⟨w*1,w*1,?_⟩
  rw [val,scaleG,c.diagonal,Nat.cast_pow]
  rw [show n-n*co n b k*w^3=n*(1-co n b k*w^3) by ring]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : e≤e+1)).trans t) _

theorem Rule.away (c : Rule n b k) (hp : p.Prime) (h3 : p ≠ 3) (e : ℕ) :
    Represents (C k) n (p^e) := by
  by_cases h : (p:ℤ) ∣ n
  · exact c.nonunit hp h3 h e
  have t := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr h
  apply lift p e hp t
  rw [if_neg h3]
  exact c.units hp h3 t

#print axioms Rule.nonunit
#print axioms Rule.away

end Sft

end ThreeCubesResearch.QC
