import Dec28BinaryQuotient

/-! Congruences for the numerator at every prime of the prescribed modulus and both auxiliary factors. -/
namespace ThreeCubesResearch.BinaryRoot

variable {n m q b t r : ℤ}

theorem pair_mark {p : ℕ} [Fact p.Prime] {u t a q r : ZMod p}
    (hq : q=1) (hp : (3:ZMod p)≠0) (h : Pair u (a*q^2) t)
    (e : u=t^3+a^3*q^5*(q+3*r)) :
    r= -q ∨ (3*r= -q ∧ p≠5) := by
  subst q
  simp only [one_pow,mul_one] at e h
  have nz := pow_ne_zero 3 h.1
  rcases h.2 with h|⟨h,h5⟩
  · left
    apply mul_left_cancel₀ (mul_ne_zero hp nz)
    linear_combination h-e
  refine Or.inr ⟨?_,h5⟩
  apply mul_left_cancel₀ nz
  linear_combination h-e

def Mark (q r : ℤ) (p : ℕ) : Prop :=
  (r:ZMod p)≠0 ∧
  ((q:ZMod p)=0 ∨ (r:ZMod p)= -q ∨ (3*(r:ZMod p)= -q ∧ p≠5))

theorem Ready.mark (h : Ready n m q b t) (hm : ¬3 ∣ m)
    (e : n=t^3+b^3*q^5*(q+3*r)) (hr : r ≡ -1 [ZMOD b*q])
    (p : ℕ) (hp : p.Prime) (dp : (p:ℤ)∣m*b*q) : Mark q r p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [mul_assoc] at dp
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dp with dm|dbq
  · have h3 : (3:ZMod p)≠0 := by
      have ne : p≠3 := by rintro rfl; exact hm (by simpa using dm)
      simpa using (ResidualPadic.prime_ne_zero Nat.prime_three ne)
    have h1 : (q:ZMod p)=1 := by
      have eq := h.primes.at_m.of_dvd (dvd_mul_of_dvd_right dm 9)
      simpa using (ZMod.intCast_eq_intCast_iff q 1 p).mpr eq
    have L := congrArg (fun x : ℤ => (x:ZMod p)) e
    have A := h.marks.at_prime p hp dm
    push_cast at L A
    have H := pair_mark (r:=(r:ZMod p)) h1 h3 A L
    refine ⟨?_,Or.inr H⟩
    intro z
    rw [z,h1] at H
    rcases H with a|⟨a,_⟩ <;> simp at a
  have a : (r:ZMod p)= -1 := by
    simpa using (ZMod.intCast_eq_intCast_iff r (-1) p).mpr (hr.of_dvd dbq)
  refine ⟨by rw [a];simp,?_⟩
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dbq with db|dq
  · have b1 : (q:ZMod p)=1 := by
      simpa using (ZMod.intCast_eq_intCast_iff q 1 p).mpr (h.primes.at_b.of_dvd db)
    exact Or.inr (.inl (by rw [b1,a]))
  exact Or.inl ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr dq)

theorem Ready.chart (h : Ready n m q b t) (hm : ¬3∣m) :
    ∃ r, Chart n m q b r t ∧ r ≡ -1 [ZMOD b*q] := by
  obtain ⟨r,e,hr⟩ := h.quotient
  have g := h.mark hm e hr
  refine ⟨r,⟨e,?_,?_,h.small e,fun p hp d => (g p hp d).2⟩,hr⟩
  · rw [Int.isCoprime_iff_nat_coprime]
    apply Nat.coprime_of_dvd
    intro p hp d a
    have d' : (p:ℤ) ∣ m*b*q := Int.natCast_dvd.mpr d
    exact (g p hp d').1 ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.natCast_dvd.mpr a))
  intro d
  exact h.primes.clean.1 ((Int.prime_three.dvd_or_dvd
    ((Int.prime_three.dvd_or_dvd d).resolve_right h.primes.clean.2)).resolve_left hm)

end ThreeCubesResearch.BinaryRoot
