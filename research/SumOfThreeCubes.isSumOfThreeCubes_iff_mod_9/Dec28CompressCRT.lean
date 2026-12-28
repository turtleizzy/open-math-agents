import Dec28CompressPin

/-! Simultaneous primitive residue classes for the three parameters. -/
namespace ThreeCubesResearch.Compress

variable {n m r a b j c d l : ℤ}

theorem Row.combine (h : Row n m a b j) (g : Row n r c d l) (cp : IsCoprime m r) :
    ∃ A B J, Row n (m*r) A B J := by
  obtain ⟨A,e,e'⟩ := NormLift.crt (show IsCoprime (m^2) (r^2) from cp.pow) a c
  obtain ⟨B,f,f'⟩ := NormLift.crt (show IsCoprime (m^2) (r^2) from cp.pow) b d
  obtain ⟨J,k,k'⟩ := NormLift.crt (show IsCoprime (m^2) (r^2) from cp.pow) j l
  have u := h.move e f k
  have v := g.move e' f' k'
  refine ⟨A,B,J,⟨?_,?_⟩⟩
  · rw [mul_pow]
    exact NormLift.combine cp.pow u.eq v.eq
  intro p hp dv
  exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd dv).elim (u.pin p hp) (v.pin p hp)

theorem row (ha : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (M : ℕ) (hm : M≠0) :
    ∃ a b j, Row n M a b j := by
  induction M using Nat.recOnPosPrimePosCoprime with
  | zero => contradiction
  | one =>
    refine ⟨0,0,0,⟨by simp [Int.modEq_iff_dvd],?_⟩⟩
    intro p hp d
    exact ((Nat.prime_iff_prime_int.mp hp).not_isUnit (isUnit_of_dvd_one (by simpa using d))).elim
  | coprime x y hx hy cp ihx ihy =>
    obtain ⟨_,_,_,a⟩ := ihx (by omega)
    obtain ⟨_,_,_,b⟩ := ihy (by omega)
    rw [Nat.cast_mul]
    exact a.combine b cp.isCoprime
  | prime_pow p k hp hk =>
    obtain ⟨a,b,j,e,g⟩ := at_power ha hp (k*2)
    rw [Nat.cast_pow]
    rw [pow_mul] at e
    refine ⟨a,b,j,⟨e,?_⟩⟩
    intro q hq d
    have qeq := (Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (show q∣p^k by exact_mod_cast d))
    subst q
    exact g

#print axioms row

end ThreeCubesResearch.Compress
