import Dec28BinaryPrepare

/-! Recover a primitive numerator and the required residue at three. -/
namespace ThreeCubesResearch.BinaryRoot

variable {n m q b t r : ℤ}

theorem Two.clean (h : Two n m b q) : ¬3∣b ∧ ¬3∣q := by
  have dv : (3:ℤ) ∣ 9*m := ⟨3*m,by ring⟩
  exact ⟨fun d => Int.prime_three.not_isUnit (h.cb.isUnit_of_dvd' dv d),
    fun d => Int.prime_three.not_isUnit (h.cq.isUnit_of_dvd' dv d)⟩

theorem Ready.quotient (h : Ready n m q b t) :
    ∃ r : ℤ, n=t^3+b^3*q^5*(q+3*r) ∧ r ≡ -1 [ZMOD b*q] := by
  have d : 3 ∣ target n q b-t^3 := by
    unfold target
    rcases h.wild.2 with ⟨_,v⟩|⟨_,v⟩
    · obtain ⟨s,hs⟩ := v.symm.dvd
      exact ⟨3*s+b^3*q^5,by linear_combination hs⟩
    · obtain ⟨s,hs⟩ := v.symm.dvd
      exact ⟨3*s+b^3*q^5-b^3*q^6,by linear_combination hs⟩
  have hc : IsCoprime (3:ℤ) (b^4) :=
    (Int.prime_three.coprime_iff_not_dvd.mpr h.primes.clean.1).pow_right
  have hc' : IsCoprime (3:ℤ) (q^6) :=
    (Int.prime_three.coprime_iff_not_dvd.mpr h.primes.clean.2).pow_right
  obtain ⟨u,hu⟩ := (hc.mul_right hc').mul_dvd d h.root.symm.dvd
  refine ⟨u*b*q-1,?_,Int.modEq_iff_dvd.mpr ⟨-u,by ring⟩⟩
  unfold target at hu
  linear_combination hu

theorem Ready.small (h : Ready n m q b t)
    (e : n=t^3+b^3*q^5*(q+3*r)) :
    (r ≡ -q [ZMOD 3] ∧ ¬9∣n) ∨ (3∣r ∧ 9∣n) := by
  have c1 : ¬3 ∣ b^3 := fun d => h.primes.clean.1 (Int.prime_three.dvd_of_dvd_pow d)
  have c2 : ¬3 ∣ q^5 := fun d => h.primes.clean.2 (Int.prime_three.dvd_of_dvd_pow d)
  have remove (x : ℤ) (hx : 3 ∣ b^3*q^5*x) : 3 ∣ x :=
    (Int.prime_three.dvd_or_dvd hx).resolve_left (fun d =>
      (Int.prime_three.dvd_or_dvd d).elim c1 c2)
  rcases h.wild.2 with ⟨v,a⟩|⟨v,a⟩
  · obtain ⟨j,hj⟩ := a.symm.dvd
    refine Or.inr ⟨remove _ ⟨j,?_⟩,v⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination hj - e
  obtain ⟨j,hj⟩ := a.symm.dvd
  have d : 3 ∣ r+q := by
    refine remove _ ⟨j,?_⟩
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    linear_combination hj - e
  exact Or.inl ⟨Int.modEq_iff_dvd.mpr (by omega),v⟩

end ThreeCubesResearch.BinaryRoot
