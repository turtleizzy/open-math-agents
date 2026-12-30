import Dec30QCIncPrimitive

/-! Cube-free cancellation in a fifth-power divisibility, without exceptions at small primes. -/
namespace ThreeCubesResearch.QC

namespace Center

theorem Free.cancel {n b q : ℤ} (hf : Free n) (hb : b ≠ 0)
    (hq : b^5 ∣ n*q) : b^3 ∣ q := by
  let z : ℚ := (q:ℚ)/↑(b^3)
  let a := z.num
  let e : ℤ := z.den
  have hc : IsCoprime a e := z.isCoprime_num_den
  have hm : a*b^3=e*q := by
    have h₀ : (a:ℚ)/(e:ℚ)=(q:ℚ)/↑(b^3) := by
      unfold a e
      push_cast
      exact Rat.num_div_den z
    have hy : (e:ℚ) ≠ 0 := by unfold e;exact_mod_cast z.den_pos.ne'
    have hx : (↑(b^3):ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero 3 hb
    have h := (div_eq_div_iff hy hx).mp h₀
    rw [mul_comm (q:ℚ)] at h
    exact_mod_cast h
  obtain ⟨m,he⟩ := hq
  have ht : n*a=e*b^2*m := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hb)
    linear_combination n*hm+e*he
  have hy : z.den=1 := by
    by_contra h₀
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd h₀
    have he : (r:ℤ) ∣ e := Int.natCast_dvd_natCast.mpr hd
    have hr' := Nat.prime_iff_prime_int.mp hr
    have ha := hc.symm.of_isCoprime_of_dvd_left he
    have hv : (r:ℤ) ∣ b :=
      hr'.dvd_of_dvd_pow (n:=3) (ha.dvd_of_dvd_mul_left (by
        rw [hm];exact dvd_mul_of_dvd_left he _))
    apply hf r hr
    apply ha.pow_left.dvd_of_dvd_mul_right
    rw [ht,show (r:ℤ)^3=r*(r:ℤ)^2 by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul he (pow_dvd_pow_of_dvd hv 2)) _
  rw [show e=1 by unfold e;rw [hy];rfl,one_mul,mul_comm a] at hm
  exact ⟨a,hm.symm⟩

#print axioms Free.cancel

end Center

end ThreeCubesResearch.QC
