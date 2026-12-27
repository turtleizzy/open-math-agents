import Dec27IDRootTower

/-! Large powers of only two fixed primes suffice to obtain normalized
cubic roots in every interval, with an extra simultaneous congruence.
The conclusion is about roots and does not assert a square discriminant. -/

namespace ThreeCubesResearch.ID
open GUCone.Approx

variable {n : ℤ} {p q m : ℕ}

theorem RootBase.live (hp : RootBase n p) (hq : RootBase n q)
    (hco : p.Coprime q) (hm : m.Coprime (p*q)) (l k : ℕ) (b : ℤ) :
    RootsLive n b m ((p*q)^l) (p^k) (q^k) := by
  intro i j
  have he : (↑((p*q)^l):ℤ)*(↑(p^k):ℤ)^i*(↑(q^k):ℤ)^j =
      (p:ℤ)^(l+k*i)*q^(l+k*j) := by
    push_cast
    rw [pow_add,pow_add,pow_mul,pow_mul,mul_pow]
    ring
  rw [he]
  obtain ⟨x,hx⟩ := hp.combine hq hco (l+k*i) (l+k*j)
  have hmp : m.Coprime p := Nat.Coprime.of_dvd_right (dvd_mul_right _ _) hm
  have hmq : m.Coprime q := Nat.Coprime.of_dvd_right (dvd_mul_left _ _) hm
  have hc : IsCoprime (m:ℤ) ((p:ℤ)^(l+k*i)*q^(l+k*j)) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast,Int.natAbs_natCast]
    exact (hmp.pow_right _).mul_right (hmq.pow_right _)
  obtain ⟨S,h1,h2⟩ := crt hc b x
  exact ⟨S,h1,(h2.pow 3).trans hx⟩

theorem RootBase.smooth (hp : RootBase n p) (hq : RootBase n q)
    (hn : ¬∃ y : ℤ, y^3=n) (hb : Bases p q)
    (hm : 0<m) (hc : m.Coprime (p*q)) (b : ℤ) (l N : ℕ)
    {u v : ℝ} (hu : u<v) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ p^i*q^j ≡ 1 [MOD m] ∧
      ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧
      S^3 ≡ n [ZMOD ((p:ℤ)*q)^l*p^i*q^j] ∧
      u < (S:ℝ)/(p^i*q^j) ∧ (S:ℝ)/(p^i*q^j) < v := by
  let k := m.totient
  have hk : 0<k := Nat.totient_pos.mpr hm
  have hp0 := zero_lt_one.trans hb.pgt
  have hq0 := zero_lt_one.trans hb.qgt
  obtain ⟨i,j,hi,hj,S,h1,h2,h3,h4⟩ := (hp.live hq hb.cop hc l k b).dense
    hn (hb.pow hk) hm (by positivity) N hu
  refine ⟨k*i,k*j,hi.trans (Nat.le_mul_of_pos_left _ hk),hj.trans (Nat.le_mul_of_pos_left _ hk),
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

theorem two_prime_roots (hn : ¬∃ y : ℤ, y^3=n) (hp : p.Prime) (hq : q.Prime)
    (hne : p≠q) (hp' : p%3=2) (hq' : q%3=2) (hpn : ¬ (p:ℤ) ∣ n)
    (hqn : ¬ (q:ℤ) ∣ n) (hm : 0<m) (hc : m.Coprime (p*q)) (b : ℤ)
    (l N : ℕ) {u v : ℝ} (hu : u<v) :
    ∃ i j : ℕ, N ≤ i ∧ N ≤ j ∧ p^i*q^j ≡ 1 [MOD m] ∧
      ∃ S : ℤ, S ≡ b [ZMOD (m:ℤ)] ∧
      S^3 ≡ n [ZMOD ((p:ℤ)*q)^l*p^i*q^j] ∧
      u < (S:ℝ)/(p^i*q^j) ∧ (S:ℝ)/(p^i*q^j) < v :=
  (RootBase.of_inert hp hp' hpn).smooth (RootBase.of_inert hq hq' hqn)
    hn ⟨hp.one_lt,hq.one_lt,(Nat.coprime_primes hp hq).mpr hne⟩ hm hc b l N hu

#print axioms two_prime_roots
end ThreeCubesResearch.ID
