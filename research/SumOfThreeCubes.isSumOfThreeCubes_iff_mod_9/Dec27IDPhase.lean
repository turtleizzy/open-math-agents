import Dec27IDValuation

/-! The residue of the twist at primes of the cube-free part of the level. -/
namespace ThreeCubesResearch.ID.Twist.Residue

variable {p : ℕ} [Fact p.Prime] {U B C S n d c A L : ℤ}

omit [Fact p.Prime] in
private theorem modular (hp : Prime (p:ℤ)) (h3 : ¬ (p:ℤ) ∣ 3)
    (hn : (p:ℤ) ∣ n) (hU : ¬ (p:ℤ) ∣ U) (hB : ¬ (p:ℤ) ∣ B) (hC : ¬ (p:ℤ) ∣ C)
    (hs : S^3 = n+3*U*B*C) (hLA : IsCoprime L A)
    (hz : (p:ℤ) ∣ S*L-3*B*A)
    (hg : (p:ℤ) ∣ d*U*L^3-9*B*c*A^3) :
    (p:ℤ) ∣ d*B-c*C := by
  have hS : ¬ (p:ℤ) ∣ S := by
    intro h
    have hw : (p:ℤ) ∣ 3*U*B*C := by
      rw [show 3*U*B*C = S^3-n by linear_combination -hs]
      exact dvd_sub (dvd_pow h (by decide)) hn
    exact hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul h3 hU) hB) hC hw
  have hA : ¬ (p:ℤ) ∣ A := by
    intro h
    have hl := (dvd_sub_left (dvd_mul_of_dvd_right h (3*B))).mp hz
    exact hp.not_isUnit ((hLA.of_isCoprime_of_dvd_left
      ((hp.dvd_or_dvd hl).resolve_left hS)).isUnit_of_dvd h)
  have hw : (p:ℤ) ∣ S^3*L^3-(3*B*A)^3 := by
    rw [← mul_pow]
    exact (Int.ModEq.pow 3 (Int.modEq_iff_dvd.mpr hz)).dvd
  have hx : (p:ℤ) ∣ 27*U*B^2*A^3*(d*B-c*C) := by
    have he : 27*U*B^2*A^3*(d*B-c*C) =
        S^3*(d*U*L^3-9*B*c*A^3) - d*U*(S^3*L^3-(3*B*A)^3) + 9*B*c*A^3*n := by
      linear_combination 9*B*c*A^3*hs
    rw [he]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hg _) (dvd_mul_of_dvd_right hw _))
      (dvd_mul_of_dvd_right hn _)
  have h27 : ¬ (p:ℤ) ∣ 27 := by
    rw [show (27:ℤ) = 3^3 by decide]
    exact fun h => h3 (hp.dvd_of_dvd_pow h)
  have hfactor := hp.not_dvd_mul (hp.not_dvd_mul (hp.not_dvd_mul h27 hU)
    (show ¬(p:ℤ) ∣ B^2 from fun h => hB (hp.dvd_of_dvd_pow h)))
    (show ¬(p:ℤ) ∣ A^3 from fun h => hA (hp.dvd_of_dvd_pow h))
  exact (hp.dvd_or_dvd hx).resolve_left hfactor

/-- A rational twist congruent to c/d up to n times a rational cube. -/
theorem phase (hn : padicValInt p n % 3 ≠ 0) (h3 : ¬ (p:ℤ) ∣ 3)
    (hd : ¬ (p:ℤ) ∣ d) (hs : S^3 = n+3*U*B*C) (q t : ℚ)
    (he : (d:ℚ) * U * (((S:ℚ)*q-3*B)^3-(n:ℚ)*q^3)
      + 9*(n:ℚ)*B*((c:ℚ)-(n:ℚ)*t^3) = 0) :
    (p:ℤ) ∣ U*B*C*(d*B-c*C) := by
  have hp := Nat.prime_iff_prime_int.mp (Fact.out : p.Prime)
  by_cases h : (p:ℤ) ∣ U*B*C
  · exact dvd_mul_of_dvd_left h _
  have hU : ¬ (p:ℤ) ∣ U := fun hu =>
    h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _)
  have hB : ¬ (p:ℤ) ∣ B := fun hb =>
    h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _)
  have hC : ¬ (p:ℤ) ∣ C := fun hc => h (dvd_mul_of_dvd_right hc _)
  have hpn : (p:ℤ) ∣ n := by
    by_contra h'
    rw [padicValInt.eq_zero_of_not_dvd h'] at hn
    contradiction
  let L : ℤ := q.num
  let A : ℤ := q.den
  have hLA : IsCoprime L A := by
    simpa only [L,A,Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast] using q.reduced
  have hq : q*(A:ℚ) = L := by
    simpa only [A,L,Int.cast_natCast] using q.mul_den_eq_num
  have h9 : ¬ (p:ℤ) ∣ 9 := by
    rw [show (9:ℤ)=3^2 by decide]
    exact fun hh => h3 (hp.dvd_of_dvd_pow hh)
  have hraw : (n:ℚ) * ((d*U*L^3-9*B*c*A^3:ℤ):ℚ) =
      ((d*U:ℤ):ℚ) * ((S*L-3*B*A:ℤ):ℚ)^3 +
      ((9*B:ℤ):ℚ)*(n:ℚ)^2*(-t*(A:ℚ))^3 := by
    push_cast
    rw [← hq]
    linear_combination -(A:ℚ)^3 * he
  obtain ⟨hz,hg⟩ := balance hn (hp.not_dvd_mul hd hU) (hp.not_dvd_mul h9 hB) hraw
  exact dvd_mul_of_dvd_right (modular hp h3 hpn hU hB hC hs hLA hz hg) _

#print axioms phase

end ThreeCubesResearch.ID.Twist.Residue
