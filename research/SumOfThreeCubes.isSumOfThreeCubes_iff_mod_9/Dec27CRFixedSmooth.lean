import Dec27CRFixedRoot

/-! A single fixed power of the second inert prime suffices for
unboundedly many hits in a given open interval. -/

namespace ThreeCubesResearch.CR
open ThreeCubesResearch.ID GUCone.Approx

variable {n : ℤ} {p q m : ℕ}

theorem fixed_smooth (hp : RootBase n p) (hq : RootBase n q)
    (hn : ¬∃ y : ℤ, y^3=n) (hb : Bases p q)
    (hm : 0<m) (hc : m.Coprime (p*q)) (b : ℤ) (l N : ℕ)
    {u v : ℝ} (hu : u<v) :
    ∃ j ≥ N, ∀ M : ℕ, ∃ i ≥ M, p^i*q^j ≡ 1 [MOD m] ∧
      ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧
      S^3 ≡ n [ZMOD ((p:ℤ)*q)^l*p^i*q^j] ∧
      u < (S:ℝ)/(p^i*q^j) ∧ (S:ℝ)/(p^i*q^j) < v := by
  let k := m.totient
  have hk : 0<k := Nat.totient_pos.mpr hm
  have hp0 := zero_lt_one.trans hb.pgt
  have hq0 := zero_lt_one.trans hb.qgt
  obtain ⟨j,hj,hj'⟩ := fixed_root_hits (hp.live hq hb.cop hc l k b)
    hn (hb.pow hk) hm (by positivity) N hu
  refine ⟨k*j,hj.trans (Nat.le_mul_of_pos_left _ hk),?_⟩
  intro M
  obtain ⟨i,hi,S,h1,h2,h3,h4⟩ := hj' M
  refine ⟨k*i,hi.trans (Nat.le_mul_of_pos_left _ hk),
    ?_,S,h1,?_,?_,?_⟩
  · have hp' := Nat.ModEq.pow_totient (Nat.Coprime.of_dvd_left (dvd_mul_right p q) hc.symm)
    have hq' := Nat.ModEq.pow_totient (Nat.Coprime.of_dvd_left (dvd_mul_left q p) hc.symm)
    simpa [pow_mul,k] using (hp'.pow i).mul (hq'.pow j)
  · push_cast at h2
    rwa [pow_mul,pow_mul]
  · push_cast at h3
    rwa [pow_mul,pow_mul]
  push_cast at h4
  rwa [pow_mul,pow_mul]

theorem two_prime_fixed (hn : ¬∃ y : ℤ, y^3=n) (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) (hp' : p%3=2) (hq' : q%3=2) (hpn : ¬ (p:ℤ) ∣ n)
    (hqn : ¬ (q:ℤ) ∣ n) (hm : 0<m) (hc : m.Coprime (p*q)) (b : ℤ)
    (l N : ℕ) {u v : ℝ} (hu : u<v) :
    ∃ j ≥ N, ∀ M : ℕ, ∃ i ≥ M, p^i*q^j ≡ 1 [MOD m] ∧
      ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧
      S^3 ≡ n [ZMOD ((p:ℤ)*q)^l*p^i*q^j] ∧
      u < (S:ℝ)/(p^i*q^j) ∧ (S:ℝ)/(p^i*q^j) < v :=
  fixed_smooth (RootBase.of_inert hp hp' hpn) (RootBase.of_inert hq hq' hqn)
    hn ⟨hp.one_lt,hq.one_lt,(Nat.coprime_primes hp hq).mpr hne⟩ hm hc b l N hu

#print axioms two_prime_fixed
end ThreeCubesResearch.CR
