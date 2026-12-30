import Dec30IXSmooth

/-! Simultaneous prime-exponent divisibility at N and the two neighboring numbers N±D with D supported at two and three. -/
namespace ThreeCubesResearch.IX.Level

open Finset
variable {N D a b q : ℕ}

lemma pow_of_dvd (hn : N ≠ 0) (hd : ∀ p, Nat.Prime p → p ∣ N → q ∣ N.factorization p) :
    ∃ a : ℕ, N=a^q := by
  refine ⟨∏ p ∈ N.primeFactors, p^(N.factorization p/q),?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hn).trans ?_
  apply Finset.prod_congr rfl
  intro p hp
  obtain ⟨hprime,hdv,_⟩ := Nat.mem_primeFactors.mp hp
  rw [← pow_mul,Nat.div_mul_cancel (hd p hprime hdv)]

lemma useful_power (hn : N ≠ 0) (h2 : ¬2 ∣ N) (h3 : ¬3 ∣ N)
    (hd : ∀ p, Nat.Prime p → 3 < p → q ∣ N.factorization p) :
    ∃ a : ℕ, N=a^q := by
  apply pow_of_dvd hn
  intro p hp hpn
  have := hp.two_le
  exact hd p hp (by
    have h2' : p≠2 := by rintro rfl;exact h2 hpn
    have h3' : p≠3 := by rintro rfl;exact h3 hpn
    omega)

lemma no_difference (hqp : q.Prime) (hq : Odd q)
    (h : (a^q).Coprime (b^q)) (hb : b^q ≠ 0) (hlt : b^q < a^q) :
    ¬ Smooth (a^q-b^q) := by
  apply odd_difference hqp hq
  · exact h.of_dvd (dvd_pow_self a hqp.ne_zero) (dvd_pow_self b hqp.ne_zero)
  · by_contra! he
    exact hb (by rw [Nat.eq_zero_of_le_zero he,zero_pow hqp.ne_zero])
  by_contra! he
  exact hlt.not_ge (Nat.pow_le_pow_left he q)

theorem odd_power (hqp : q.Prime) (hq : Odd q)
    (hd : 0<D) (hn : D<N) (h : N.Coprime D) (hs : Smooth D)
    (h2 : 2 ∣ N ∨ 2 ∣ D)
    (hN : ∀ p, Nat.Prime p → p ∣ N → q ∣ N.factorization p)
    (hA : ∀ p, Nat.Prime p → 3 < p → q ∣ (N+D).factorization p)
    (hB : ∀ p, Nat.Prime p → 3 < p → q ∣ (N-D).factorization p) : False := by
  have h2' : ¬ (2 ∣ N ∧ 2 ∣ D) := fun ⟨u,v⟩ => not_common h 2 Nat.prime_two u v
  have h3' : ¬ (3 ∣ N ∧ 3 ∣ D) := fun ⟨u,v⟩ => not_common h 3 Nat.prime_three u v
  obtain ⟨a,ha⟩ := pow_of_dvd (show N≠0 by omega) hN
  by_cases h3 : 3 ∣ N+D
  · obtain ⟨b,hb⟩ := useful_power (show N-D≠0 by omega) (by omega) (by omega) hB
    have hc : (a^q).Coprime (b^q) := by
      rw [← ha,← hb,Nat.coprime_self_sub_right hn.le];exact h
    exact no_difference hqp hq hc (by omega) (by omega) (by rw [show a^q-b^q=D by omega];exact hs)
  obtain ⟨b,hb⟩ := useful_power (show N+D≠0 by omega) (by omega) h3 hA
  have hc : (b^q).Coprime (a^q) := by
    rw [← ha,← hb,Nat.coprime_self_add_left];exact h.symm
  exact no_difference hqp hq hc (by omega) (by omega) (by rw [show b^q-a^q=D by omega];exact hs)

#print axioms pow_of_dvd
#print axioms odd_power

end ThreeCubesResearch.IX.Level
