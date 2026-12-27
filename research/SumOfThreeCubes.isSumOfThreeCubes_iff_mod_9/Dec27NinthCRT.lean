import Dec27NinthPair

/-! A single direction allows simultaneous tests at all primes to arbitrary precision. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {n v L w : ℤ}

theorem Arm.at_power (h : Arm n v L w) (hn : allowed n) {p : ℕ} (hp : p.Prime)
    (k : ℕ) : ∃ x y z : ℤ, F (L*(x+y)) (L*(x-y)) z ≡ n [ZMOD (p:ℤ)^k] := by
  by_cases hd : (p:ℤ)∣L
  · have hne : p≠3 := by
      intro e
      subst p
      have a := h.distinct.of_isCoprime_of_dvd_left hd
      exact Int.prime_three.not_dvd_one (a.dvd_of_dvd_mul_left (dvd_mul_right _ _))
    have w0 : (w:ZMod p)≠0 := by
      intro e
      have cp := h.unit.of_isCoprime_of_dvd_left hd
      have d := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e
      exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one
        (cp.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left d 1))
    have rw3 : (w:ZMod p)^3=n := sub_eq_zero.mp (by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hd.trans h.residue))
    obtain ⟨z,_,hz⟩ := CubicPatch.cube_smooth hp hne w0 rw3 k
    exact ⟨0,0,z,by simpa [F] using (Int.modEq_iff_dvd.mpr hz).symm⟩
  rw [←Int.natCast_pow]
  apply unit_mod hn (pow_ne_zero k hp.ne_zero)
  rw [Int.natCast_pow]
  exact ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hd).symm.pow_right

theorem Arm.simultaneous (h : Arm n v L w) (hn : allowed n) {M : ℕ} (hm : M≠0) :
    ∃ x y z : ℤ, F (L*(x+y)) (L*(x-y)) z ≡ n [ZMOD (M:ℤ)] := by
  have rows (q : ℕ) : ∃ x y z : ℤ, q∈M.primeFactors →
      F (L*(x+y)) (L*(x-y)) z ≡ n [ZMOD (q:ℤ)^(M.factorization q+2)] := by
    by_cases hq : q∈M.primeFactors
    · obtain ⟨x,y,z,e⟩ := h.at_power hn (Nat.prime_of_mem_primeFactors hq) (M.factorization q+2)
      exact ⟨x,y,z,fun _ => e⟩
    exact ⟨0,0,0,fun e => (hq e).elim⟩
  choose a b c he using rows
  obtain ⟨x,hx⟩ := CubicPatch.combine M a
  obtain ⟨y,hy⟩ := CubicPatch.combine M b
  obtain ⟨z,hz⟩ := CubicPatch.combine M c
  refine ⟨x,y,z,CubicPatch.reassemble hm ?_⟩
  intro q hq
  have u := ((hx q hq).add (hy q hq)).mul_left L
  have t := ((hx q hq).sub (hy q hq)).mul_left L
  exact (((u.pow 3).add (t.pow 3)).add ((hz q hq).pow 3)).trans (he q hq)

#print axioms Arm.simultaneous

end ThreeCubesResearch.Ninth
