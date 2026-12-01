import OMAReductions.R_oeis_a399669_R3

namespace A399669

open OMA.R_oeis_a399669_R3

/-- Away from multiples of three, a single ordinary prime partition yields a
new summand at the same even number. The threshold is sharp at index five. -/
theorem witness_iff_goldbach {n : ℕ} (hn : 5 < n) (h3 : ¬3 ∣ n) :
    (∃ r : ℕ, r.Prime ∧ r < 2*n ∧ ¬(2*n-r).Prime ∧ (2*n+2-r).Prime) ↔
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=2*n+2 := by
  constructor
  · rintro ⟨r, hr, hlt, _, hq⟩
    exact ⟨r, _, hr, hq, by omega⟩
  rintro ⟨p, q, hp, hq, he⟩
  rcases witness_or_twins (by omega) hp hq he with done' | ⟨hp', hq'⟩
  · exact done'
  have hp3 := upper_twin_mod_three hp hp'
  have hq3 := upper_twin_mod_three hq hq'
  have hn3 : n % 3 = 2 := by omega
  have h57 : (2*n-5).Prime := by
    rcases (show p=5 ∨ q=5 by omega) with h | h
    · simpa only [show 2*n-5=q-2 by omega] using hq'
    · simpa only [show 2*n-5=p-2 by omega] using hp'
  refine ⟨7, by decide, by omega, ?_, by simpa only [show 2*n+2-7=2*n-5 by omega] using h57⟩
  intro hp7
  have := prime_dvd_three_class hp7 (by omega)
  omega

/-- For the remaining progression, mod 5 is restrictive in two of its five
subclasses: any partition whose summands avoid seven and differ modulo five
already provides a new prime summand. -/
theorem witness_of_distinct_classes_five {n p q : ℕ} (hn : 5 < n) (h3 : 3 ∣ n)
    (h5 : n%5=2 ∨ n%5=3) (hp : p.Prime) (hq : q.Prime) (he : p+q=2*n+2)
    (hp7 : p≠7) (hq7 : q≠7) (hpq : p%5≠q%5) :
    ∃ r : ℕ, r.Prime ∧ r < 2*n ∧ ¬(2*n-r).Prime ∧ (2*n+2-r).Prime := by
  rcases witness_or_twins (by omega) hp hq he with done' | ⟨hp', hq'⟩
  · exact done'
  have hp3 := upper_twin_mod_three hp hp'
  have hq3 := upper_twin_mod_three hq hq'
  have residues {u : ℕ} (h : u.Prime) (ht : (u-2).Prime) (h5 : u≠5) (h7 : u≠7) :
      u%5=1 ∨ u%5=3 ∨ u%5=4 := by
    have hl := ht.two_le
    have hc (x : ℕ) (hx : x.Prime) (hd : x%5=0) := hx.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero hd)
    by_cases h0 : u%5=0
    · rcases hc _ h h0 with h | h <;> omega
    by_cases h2 : u%5=2
    · rcases hc _ ht (by omega) with h | h <;> omega
    omega
  have hp5 := residues hp hp' (by omega) hp7
  have hq5 := residues hq hq' (by omega) hq7
  omega

theorem witness_fails_at_five :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=2*5+2) ∧
    ¬∃ r : ℕ, r.Prime ∧ r < 2*5 ∧ ¬(2*5-r).Prime ∧ (2*5+2-r).Prime := by
  refine ⟨⟨5,7,by decide,by decide,by decide⟩, ?_⟩
  rintro ⟨r,h,hr,hold,hnew⟩
  interval_cases r <;> norm_num at *

#print axioms witness_fails_at_five
#print axioms witness_iff_goldbach
#print axioms witness_of_distinct_classes_five

end A399669
