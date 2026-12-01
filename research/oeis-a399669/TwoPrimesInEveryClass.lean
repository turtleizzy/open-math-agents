import Mathlib

namespace A399669

/-- Prescribe the class of an upper partner and ensure that its predecessor by two
has a proper prime divisor outside the modulus. -/
private theorem prime_with_composite_predecessor {M x : ℕ} (hM : 0 < M) (hx : x.Coprime M) (Q : ℕ) :
    ∃ q > max Q 2, q.Prime ∧ q ≡ x [MOD M] ∧ ¬ (q - 2).Prime := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (M + 3)
  have hc : M.Coprime r := (hrp.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd hM hd
    omega)).symm
  let c := Nat.chineseRemainder hc x 2
  have hc2 : (2 : ℕ).Coprime r := (hrp.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega)).symm
  have hu : (c : ℕ).Coprime (M * r) := by
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨c.property.1.gcd_eq.trans hx, c.property.2.gcd_eq.trans hc2⟩
  have hrpos := hrp.pos
  obtain ⟨q, hq, hqp, hqc⟩ := Nat.forall_exists_prime_gt_and_modEq (r + Q + 2) (by positivity) hu
  have hqr := (hqc.of_dvd (dvd_mul_left r M)).trans c.property.2
  have hd : r ∣ q - 2 := (Nat.modEq_iff_dvd' (by omega : 2 ≤ q)).mp hqr.symm
  refine ⟨q, by omega, hqp, (hqc.of_dvd (dvd_mul_right M r)).trans c.property.1, ?_⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd r hd with h | h <;> omega

/-- Every even residue is a sum of two units modulo an even modulus. At each
prime divisor choose 1 unless this would make the complementary class zero. -/
theorem even_unit_sum (m a : ℕ) (hm : 0 < m) : ∃ x y : ℕ,
    x.Coprime (2*m) ∧ y.Coprime (2*m) ∧ x+y ≡ 2*a+2 [MOD 2*m] := by
  let M := 2*m
  let T := 2*a+2
  let f := fun r : ℕ => if T ≡ 1 [MOD r] then 2 else 1
  have hpos : 0 < M := by dsimp [M]; omega
  let c := Nat.chineseRemainderOfFinset f id M.primeFactors
    (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero)
    (fun i hi j hj h => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi)
      (Nat.prime_of_mem_primeFactors hj)).mpr h)
  let x : ℕ := c
  let y := T + M*x - x
  have hxe : x ≤ M*x := Nat.le_mul_of_pos_left _ hpos
  have hsum : x+y ≡ T [MOD M] := by
    rw [show x+y = T + M*x by dsimp [y]; omega]
    simp [Nat.ModEq, Nat.add_mod]
  have hlocal (r : ℕ) (hr : r.Prime) (hrM : r ∣ M) :
      ¬r ∣ x ∧ ¬r ∣ y := by
    have hsmall := hr.two_le
    have hc : x ≡ f r [MOD r] := c.property r (hr.mem_primeFactors hrM hpos.ne')
    have hxy := hsum.of_dvd hrM
    by_cases h : T ≡ 1 [MOD r]
    · have hr3 : 2 < r := by
        by_contra! H
        have : r = 2 := by omega
        subst r
        change (2*a+2) % 2 = 1 % 2 at h
        omega
      simp [f, h] at hc
      constructor
      · intro d
        have h2 := hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr d)
        have := Nat.le_of_dvd (by decide : 0 < 2) (Nat.modEq_zero_iff_dvd.mp h2)
        omega
      · intro d
        have hx1 : x ≡ 1 [MOD r] := by
          simpa using ((Nat.ModEq.refl x).add (Nat.modEq_zero_iff_dvd.mpr d)).symm.trans (hxy.trans h)
        have hh := hc.symm.trans hx1
        change 2 % r = 1 % r at hh
        rw [Nat.mod_eq_of_lt hr3,Nat.mod_eq_of_lt (by omega)] at hh
        omega
    · simp [f, h] at hc
      constructor
      · intro d
        have hd := Nat.modEq_zero_iff_dvd.mp (hc.symm.trans (Nat.modEq_zero_iff_dvd.mpr d))
        have := Nat.le_of_dvd (by decide : 0 < 1) hd
        omega
      · intro d
        apply h
        simpa using hxy.symm.trans (hc.add (Nat.modEq_zero_iff_dvd.mpr d))
  refine ⟨x,y,?_,?_,hsum⟩ <;> by_contra h
  all_goals obtain ⟨r, hr, hrd, hrM⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  · exact (hlocal r hr hrM).1 hrd
  · exact (hlocal r hr hrM).2 hrd

def CountedPrime (n p : ℕ) : Prop :=
  p.Prime ∧ p < 2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime

/-- Every residue class of indices has arbitrarily large members with two distinct counted
primes forming a single partition. One of the two primes may be held fixed across the family. -/
theorem two_counted_primes (m a : ℕ) (hm : 0 < m) (Q : ℕ) :
    ∃ q > Q, ∀ B : ℕ, ∃ n > B, n ≡ a [MOD m] ∧ ∃ p > max B q,
      p+q = 2*n+2 ∧ CountedPrime n p ∧ CountedPrime n q := by
  obtain ⟨x,y,hx,hy,hxy⟩ := even_unit_sum m a hm
  obtain ⟨q,hq,hqp,hqx,hqc⟩ := prime_with_composite_predecessor (by positivity) hx Q
  refine ⟨q, by omega, ?_⟩
  intro B
  obtain ⟨p,hp,hpp,hpy,hpc⟩ := prime_with_composite_predecessor (by positivity) hy (2*(B+a)+q+4)
  have hsum := (hqx.add hpy).trans hxy
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2*a+2 ≤ q+p)).mp hsum.symm
  let n := a+m*t
  have heq : q+p=2*n+2 := by dsimp [n]; rw [ht]; ring
  have hn : n ≡ a [MOD m] := by simp [n, Nat.ModEq, Nat.add_mod]
  refine ⟨n, by omega, hn, p, by omega, by omega, ⟨hpp, by omega, ?_, ?_⟩, ⟨hqp, by omega, ?_, ?_⟩⟩
  · rwa [show 2*n-p=q-2 by omega]
  · rwa [show 2*n+2-p=q by omega]
  · rwa [show 2*n-q=p-2 by omega]
  · rwa [show 2*n+2-q=p by omega]

end A399669
