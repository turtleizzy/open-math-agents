import Dec26NormDenominator

/-! Extract a square from a common factor without computing prime
valuations. This permits cancellation even when the denominator shares
odd prime divisors with the companion point. -/
namespace ThreeCubesResearch.NormParity

theorem split_signed {c : ℤ} (hc : c≠0) (a : ℤ) :
    ∃ d u r : ℤ, 0<d ∧ u≠0 ∧ IsCoprime u r ∧ c=d*u ∧ a=d*r := by
  have hd := Int.gcd_pos_of_ne_zero_left a hc
  obtain ⟨u,hu⟩ := Int.gcd_dvd_left c a
  obtain ⟨r,hr⟩ := Int.gcd_dvd_right c a
  have hd' : 0 < (c.gcd a : ℤ) := by omega
  refine ⟨c.gcd a,u,r,hd',right_ne_zero_of_mul (show (c.gcd a:ℤ)*u≠0 by omega),?_,hu,hr⟩
  have h := Int.gcd_mul_left (c.gcd a) u r
  rw [← hu,← hr,Int.natAbs_natCast] at h
  exact Int.isCoprime_iff_gcd_eq_one.mpr (Nat.eq_of_mul_eq_mul_left hd (by simpa using h.symm))

theorem extract_square {H g d u E : ℤ} (hd : 0<d) (hg : 0<g)
    (dp : IsCoprime d H) (de : IsCoprime d E) (eq : H*g^2=d*u*E) :
    ∃ i L : ℤ, 0 < i ∧ 0 < L ∧ d=i^2*L ∧ L ∣ u := by
  have dd : d ∣ g^2 := dp.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_right d _) _)
  obtain ⟨i,w,e,hi,_,cop,di,gw⟩ := gcd_pair hd hg
  have he := Int.pos_of_mul_pos_right (show 0 < i*e by omega) hi
  have ie : i∣e := by
    apply (cop.pow_right (n:=2)).dvd_of_dvd_mul_left
    apply (mul_dvd_mul_iff_right he.ne').mp
    rw [← di,mul_assoc,← sq,← mul_pow,← gw]
    exact dd
  obtain ⟨L,hL⟩ := ie
  have hpos := Int.pos_of_mul_pos_right (show 0 < i*L by omega) hi
  have dL : d=i^2*L := by rw [di,hL]; ring
  refine ⟨i,L,hi,hpos,dL,?_⟩
  have cp := de.of_isCoprime_of_dvd_left (show L∣d from ⟨i^2,by rw [dL,mul_comm]⟩)
  apply cp.dvd_of_dvd_mul_right
  refine ⟨H*w^2,?_⟩
  apply mul_left_cancel₀ hd.ne'
  rw [← mul_assoc,← eq,dL,gw,hL]
  ring

theorem remove_square_mod4 {d n : ℤ} (h : (d^2*n)%4=3) : n%4=3 := by
  have a : (d:ZMod 4)^2*n=3 := by
    have e := (ZMod.intCast_eq_intCast_iff (d^2*n) 3 4).mpr h
    simpa using e
  have b : ∀ x y : ZMod 4, x^2*y=3 → y=3 := by decide
  exact (ZMod.intCast_eq_intCast_iff n 3 4).mp (by simpa using b _ _ a)

end ThreeCubesResearch.NormParity
