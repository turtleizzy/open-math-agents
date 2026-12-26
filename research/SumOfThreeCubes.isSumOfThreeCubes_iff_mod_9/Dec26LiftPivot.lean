import Dec26LiftColumn

/-! A first-order change of determinant. No assumption at primes
where the starting determinant vanishes is required. -/
namespace ThreeCubesResearch.NormLift

theorem avoid (T a b : ℤ) (hT : T≠0) (cp : IsCoprime a b) :
    ∃ t, IsCoprime (a+t*b) T := by
  have h : Primitive T a 0 b 0 := by
    intro p hp _ ha _ hb _
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (cp.isUnit_of_dvd' ha hb)
  obtain ⟨t,ht⟩ := column hT h
  refine ⟨t,Int.isCoprime_iff_gcd_eq_one.mpr ?_⟩
  change Nat.Coprime (a+t*b).natAbs T.natAbs
  apply Nat.coprime_of_dvd
  intro p hp ha h
  exact ht p hp (Int.natAbs_dvd_natAbs.mp (by simpa using h))
    (Int.natAbs_dvd_natAbs.mp (by simpa using ha)) (by simp)

theorem normalize_delta (D T : ℤ) (hT : T≠0) :
    ∃ k a b : ℤ, D=k*a ∧ 16*T=k*b ∧ IsCoprime a b := by
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left D (16*T)
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right D (16*T)
  have hn := (mul_ne_zero_iff.mp (show (Int.gcd D (16*T):ℤ)*b≠0 by
    rw [←hb];exact mul_ne_zero (by decide) hT)).1
  refine ⟨_,a,b,ha,hb,Int.gcdA D (16*T),Int.gcdB D (16*T),?_⟩
  apply mul_left_cancel₀ hn
  calc
    _ = D*Int.gcdA D (16*T) + 16*T*Int.gcdB D (16*T) := by
      linear_combination -Int.gcdA D (16*T)*ha - Int.gcdB D (16*T)*hb
    _ = _ := by rw [←Int.gcd_eq_gcd_ab,mul_one]

theorem pivot (D T : ℤ) (hT : T≠0) :
    ∃ k t : ℤ, k∣16*T ∧ ∀ H D' : ℤ,
      D+16*T*t+4*T*D*H ≡ D' [ZMOD (4*T)^2] →
      ∃ j : ℤ, D'=k*j ∧ IsCoprime j T := by
  obtain ⟨k,a,b,ha,hb,cp⟩ := normalize_delta D T hT
  obtain ⟨t,ht⟩ := avoid T a b hT cp
  refine ⟨k,t,⟨b,hb⟩,?_⟩
  intro H D' hd
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp hd
  refine ⟨a+t*b+T*(4*a*H+b*z),?_,ht.add_mul_left_left _⟩
  linear_combination hz+(1+4*T*H)*ha+(t+T*z)*hb

#print axioms pivot

end ThreeCubesResearch.NormLift
