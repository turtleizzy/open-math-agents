import Dec27CRSplitPower

/-! Arbitrary split multipliers with prescribed prime powers and signs. -/

namespace ThreeCubesResearch.CRSplit

variable {m : ℤ}

/-- For each marked prime p the user chooses a cubic root a, a conjugate
j with j² = −3 mod p, a positive order e and a unit u. The first nonzero
digit of the residual at p is u. The chosen conjugate carries the entire
order, at any compatible lift of j. -/
theorem allocation (hm : 0<m) (h3 : ¬3∣m) (M : ℕ) (T : ℕ → Prop)
    (a j u : ℕ → ℤ) (e : ℕ → ℕ)
    (h : ∀ p : ℕ, p.Prime → p≤M → T p → p%3=1 ∧ (p:ℤ)∣m^2*(a p)^3-3 ∧
      (p:ℤ)∣(j p)^2+3 ∧ 0<e p ∧ ¬(p:ℤ)∣u p) (L : ℤ) :
    ∃ K B C D t z : ℤ, Chart m 1 K B C D t z ∧ L<z ∧
      (∀ p : ℕ, p.Prime → p≤M → T p →
        z ≡ a p [ZMOD p] ∧
        m^2*z^3-3 ≡ (p:ℤ)^(e p)*u p [ZMOD (p:ℤ)^(e p+1)] ∧
        ExactPower p (e p) (m^2*z^3-3) ∧
        (∀ J : ℤ, J ≡ j p [ZMOD p] → (p:ℤ)^(e p+1) ∣ J^2+3 →
          ExactPower p (e p) (side m K B z t J) ∧ ¬(p:ℤ) ∣ side m K B z t (-J))) ∧
      (∀ p : ℕ, p.Prime → (p:ℤ)∣m^2*z^3-3 → p%3=1 ∧ (p>M ∨ T p)) := by
  let b (p : ℕ) := (p:ℤ)^(e p)*u p
  obtain ⟨K,B,C,D,t,z,c,hz,d,sp⟩ := prescribed hm h3 M T a j b e (by
    intro p hp hl ht
    obtain ⟨hs,ha,hj,he,_⟩ := h p hp hl ht
    exact ⟨hs,ha,hj,dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _⟩) L
  refine ⟨K,B,C,D,t,z,c,hz,?_,sp⟩
  intro p hp hl ht
  obtain ⟨hs,_,_,_,hu⟩ := h p hp hl ht
  have hd := d p hp hl ht
  exact ⟨hd.root,hd.value,Direction.exact hp hs c hu hd⟩

theorem assemble {n : ℕ} (hn : 0<n) {x y : ℤ}
    (h : ∀ p : ℕ, p.Prime → p∣n → x ≡ y [ZMOD (p:ℤ)^(n.factorization p+1)]) :
    x ≡ y [ZMOD n] := by
  rw [Int.modEq_iff_dvd,Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp hk
  by_cases hz : k=0
  · simp [hz]
  have hm := h p hp (dvd_trans (dvd_pow_self _ hz) hk)
  have le := (hp.pow_dvd_iff_le_factorization hn.ne').mp hk
  rw [←Int.natCast_dvd,Int.natCast_pow]
  exact dvd_trans (pow_dvd_pow _ (by omega)) hm.dvd

/-- For a split multiplier d supported on primes where the cubic has a
root, and J supported at exactly those primes, the residual is d times a
cofactor A in any prescribed unit class modulo J. The cofactor has only
split divisors greater than M. -/
theorem cofactor (hm : 0<m) (h3 : ¬3∣m) {d J : ℕ} (hd : 0<d) (hJ : 0<J)
    (cover : d∣J) (supp : ∀ p : ℕ, p.Prime → p∣J → p∣d)
    (good : ∀ p : ℕ, p.Prime → p∣d → p%3=1 ∧ ∃ a : ℤ, (p:ℤ)∣m^2*a^3-3)
    {u : ℤ} (hu : IsCoprime (J:ℤ) u) (M : ℕ) (L : ℤ) :
    ∃ z A : ℤ, L<z ∧ z%3=1 ∧ 2∣m*z ∧ m^2*z^3-3=d*A ∧ A ≡ u [ZMOD J] ∧
      ∀ p : ℕ, p.Prime → (p:ℤ)∣A → p>M ∧ p%3=1 := by
  let T (p : ℕ) := p∣d
  let N := max M (d*J)
  have localData (p : ℕ) : ∃ a j : ℤ, p.Prime → T p →
      p%3=1 ∧ (p:ℤ)∣m^2*a^3-3 ∧ (p:ℤ)∣j^2+3 ∧ (p:ℤ)∣(d:ℤ)*u := by
    by_cases h : p.Prime ∧ T p
    · obtain ⟨hs,a,ha⟩ := good p h.1 h.2
      obtain ⟨j,hj⟩ := split_sqrt_prime h.1 hs
      have pd : p∣d := h.2
      exact ⟨a,j,fun _ _ => ⟨hs,ha,by simpa using hj.symm.dvd,
        dvd_mul_of_dvd_left (by exact_mod_cast pd) _⟩⟩
    exact ⟨0,0,fun hp ht => (h ⟨hp,ht⟩).elim⟩
  choose a j he using localData
  have pos := Nat.mul_pos hd hJ
  obtain ⟨K,B,C,D,t,z,c,hz,dir,sp⟩ := prescribed hm h3 N T a j
    (fun _ => d*u) (fun p => (d*J).factorization p) (fun p hp _ => he p hp) L
  have eq : m^2*z^3-3 ≡ (d:ℤ)*u [ZMOD ((d*J:ℕ):ℤ)] := by
    apply assemble pos
    intro p hp pd
    have hl : p≤N := (Nat.le_of_dvd pos pd).trans (le_max_right _ _)
    have ht : T p := (hp.dvd_mul.mp pd).elim id (supp p hp)
    exact (dir p hp hl ht).value
  rw [Int.natCast_mul] at eq
  obtain ⟨v,hv⟩ := eq.symm.dvd
  let A := u+J*v
  have e : m^2*z^3-3=(d:ℤ)*A := by unfold A;linear_combination hv
  refine ⟨z,A,hz,c.mod_z h3,c.pair,e,Int.ModEq.symm
    (Int.modEq_iff_dvd.mpr ⟨v,by unfold A;ring⟩),?_⟩
  intro p hp pa
  have ds := sp p hp (by rw [e];exact dvd_mul_of_dvd_right pa _)
  refine ⟨?_,ds.1⟩
  have nt : ¬T p := by
    intro pd
    have pj : (p:ℤ)∣J := by exact_mod_cast dvd_trans (show p∣d from pd) cover
    have pu : (p:ℤ)∣u := by
      have h := dvd_sub pa (dvd_mul_of_dvd_left pj v)
      simpa [A] using h
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit
      ((hu.of_isCoprime_of_dvd_left pj).isUnit_of_dvd pu)
  exact lt_of_le_of_lt (le_max_left _ _) (ds.2.resolve_right nt)

#print axioms allocation
#print axioms cofactor

end ThreeCubesResearch.CRSplit
