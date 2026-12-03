import Mathlib

/-! A finite local test for an integral multiple in a cyclic subgroup.
The hypotheses encode periodicity and coprime descent at exceptional
primes, and divisibility of boundary indices at the remaining primes. -/
namespace ThreeCubesResearch.CyclicFlexIntegralSieve

theorem gcd_at_exceptional {ok : ℕ → Prop} {k N : ℕ} (hN : 0 < N)
    (at_k : ok k) (at_next : ok (k+N))
    (recover : ∀ a b d : ℕ, Nat.Coprime a b → ok (a*d) → ok (b*d) → ok d) :
    ok (Nat.gcd k N) := by
  let g := Nat.gcd k N
  have pos : 0 < g := Nat.gcd_pos_of_pos_right k hN
  have left : k/g*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have right : N/g*g = N := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  apply recover (k/g) (N/g+k/g) g
  · exact Nat.coprime_add_self_right.mpr (Nat.coprime_div_gcd_div_gcd pos)
  · rwa [left]
  · rwa [Nat.add_mul, right, left, Nat.add_comm]

theorem local_to_divisor (ok : ℕ → ℕ → Prop) (S : Finset ℕ) {N : ℕ} (hN : 0 < N)
    (period : ∀ p ∈ S, ∀ k, ok p k → ok p (k+N))
    (exceptional : ∀ p ∈ S, ∀ a b d, Nat.Coprime a b →
      ok p (a*d) → ok p (b*d) → ok p d)
    (regular : ∀ p ∉ S, ∀ d k, d ∣ k → ok p k → ok p d)
    (finiteTests : ∀ F : Finset ℕ, ∃ k : ℕ, 0 < k ∧ ∀ p ∈ F, ok p k) :
    ∃ d ∈ N.divisors, ∀ p, ok p d := by
  classical
  by_contra no
  push Not at no
  let witness (d : ℕ) : ℕ := if hd : d ∈ N.divisors then (no d hd).choose else 0
  obtain ⟨k,_,hit⟩ := finiteTests (S ∪ N.divisors.image witness)
  let d := Nat.gcd k N
  have mem : d ∈ N.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., hN.ne'⟩
  have fail : ¬ ok (witness d) d := by
    simpa only [witness, dif_pos mem] using (no d mem).choose_spec
  have hk := hit (witness d) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem))
  apply fail
  by_cases hs : witness d ∈ S
  · exact gcd_at_exceptional hN hk (period _ hs _ hk) (exceptional _ hs)
  · exact regular _ hs _ _ (Nat.gcd_dvd_left ..) hk

#print axioms gcd_at_exceptional
#print axioms local_to_divisor
end ThreeCubesResearch.CyclicFlexIntegralSieve
