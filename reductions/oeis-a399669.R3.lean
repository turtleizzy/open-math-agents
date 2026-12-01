import OMAStatements.S_oeis_a399669

/-!
A prime partition of 2n+2 yields a new prime at the next even number
as soon as one summand q has a nonprime predecessor q-2.
If q and q-2 are prime, then q is 5 or is 1 modulo 3. Consequently,
ordinary Goldbach suffices when n is 1 modulo 3. When n is 2 modulo 3,
the only potentially unusable unordered pair consists of 5 and 2n-3.
-/

namespace OMA.R_oeis_a399669_R3

def H1 : Prop :=
  ∀ n : ℕ, 105 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2

def H2 : Prop :=
  ∀ n : ℕ, 105 < n → n % 3 = 2 → (2 * n - 3).Prime → (2 * n - 5).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ p ≠ 5 ∧ q ≠ 5

def H3 : Prop :=
  ∀ n : ℕ, 105 < n → n % 3 = 0 → ¬ (2 * n - 1).Prime →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ ¬ (q - 2).Prime

lemma prime_dvd_three_class {p : ℕ} (hp : p.Prime) (h : p % 3 = 0) : p = 3 := by
  have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega

lemma upper_twin_mod_three {p : ℕ} (hp : p.Prime) (ht : (p - 2).Prime) :
    p = 5 ∨ p % 3 = 1 := by
  have hl := ht.two_le
  by_cases hz : p % 3 = 0
  · have := prime_dvd_three_class hp hz
    omega
  by_cases h : p % 3 = 1
  · exact Or.inr h
  · have := prime_dvd_three_class ht (by omega)
    omega

lemma witness_of_partition {n p q : ℕ} (hn : 4 < n)
    (hp : p.Prime) (hq : q.Prime) (hs : p + q = 2 * n + 2) (ht : ¬ (q - 2).Prime) :
    ∃ r : ℕ, r.Prime ∧ r < 2 * n ∧ ¬ (2 * n - r).Prime ∧ (2 * n + 2 - r).Prime := by
  have hq' : 2 < q := by
    have := hq.two_le
    rcases hp.eq_two_or_odd with h | h <;> omega
  exact ⟨p, hp, by omega, by simpa only [show 2 * n - p = q - 2 by omega] using ht,
    by simpa only [show 2 * n + 2 - p = q by omega] using hq⟩

lemma witness_or_twins {n p q : ℕ} (hn : 4 < n)
    (hp : p.Prime) (hq : q.Prime) (hs : p + q = 2 * n + 2) :
    (∃ r : ℕ, r.Prime ∧ r < 2 * n ∧ ¬ (2 * n - r).Prime ∧ (2 * n + 2 - r).Prime) ∨
      ((p - 2).Prime ∧ (q - 2).Prime) := by
  by_cases hq' : (q - 2).Prime
  · by_cases hp' : (p - 2).Prime
    · exact Or.inr ⟨hp', hq'⟩
    · exact Or.inl (witness_of_partition hn hq hp (by omega) hp')
  · exact Or.inl (witness_of_partition hn hp hq hs hq')

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399669.main := by
  intro goldbach alternate remaining n hn
  by_cases hzero : n % 3 = 0
  · by_cases hthree : (2 * n - 1).Prime
    · exact witness_of_partition (by omega) hthree (by decide : Nat.Prime 3) (by omega) (by decide)
    · obtain ⟨p, q, hp, hq, hs, ht⟩ := remaining n hn hzero hthree
      exact witness_of_partition (by omega) hp hq hs ht
  obtain ⟨p, q, hp, hq, hs⟩ := goldbach n hn
  rcases witness_or_twins (by omega) hp hq hs with result | ⟨hpt, hqt⟩
  · exact result
  have hpmod := upper_twin_mod_three hp hpt
  have hqmod := upper_twin_mod_three hq hqt
  have htwo : n % 3 = 2 := by omega
  have hfive : p = 5 ∨ q = 5 := by omega
  have hexception : (2 * n - 3).Prime ∧ (2 * n - 5).Prime := by
    rcases hfive with h | h
    · exact ⟨by simpa only [show 2 * n - 3 = q by omega] using hq,
        by simpa only [show 2 * n - 5 = q - 2 by omega] using hqt⟩
    · exact ⟨by simpa only [show 2 * n - 3 = p by omega] using hp,
        by simpa only [show 2 * n - 5 = p - 2 by omega] using hpt⟩
  obtain ⟨r, s, hr, hs', hrs, hr5, hs5⟩ :=
    alternate n hn htwo hexception.1 hexception.2
  rcases witness_or_twins (by omega) hr hs' hrs with result | ⟨hrt, hst⟩
  · exact result
  · have hrmod := upper_twin_mod_three hr hrt
    have hsmod := upper_twin_mod_three hs' hst
    omega

lemma necessary (h : type_of% @OMA.S_oeis_a399669.main) : H1 ∧ H2 ∧ H3 := by
  have partition (n : ℕ) (hn : 105 < n) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n + 2 ∧ ¬ (q - 2).Prime := by
    obtain ⟨p, hp, hlt, hold, hnew⟩ := h n hn
    exact ⟨p, 2 * n + 2 - p, hp, hnew, by omega,
      by simpa only [show 2 * n + 2 - p - 2 = 2 * n - p by omega] using hold⟩
  refine ⟨?_, ?_, fun n hn _ _ => partition n hn⟩
  · intro n hn
    obtain ⟨p, q, hp, hq, hs, _⟩ := partition n hn
    exact ⟨p, q, hp, hq, hs⟩
  · intro n hn _ _ hprev
    obtain ⟨p, q, hp, hq, hs, ht⟩ := partition n hn
    refine ⟨p, q, hp, hq, hs, ?_, ?_⟩
    · intro h5
      exact ht (by simpa only [show q - 2 = 2 * n - 5 by omega] using hprev)
    · rintro rfl
      exact ht (by decide)

end OMA.R_oeis_a399669_R3
