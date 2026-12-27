import Dec27TripSplit

/-! The scaled sum can have only split primes in its denominator. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

private theorem divide_sum {J b u v c : ℤ} (hb : 0 < b)
    (hj : IsCoprime J b) (hu : IsCoprime u v)
    (e : J*(J^2*v^2+3*u^2*b^2)=c*b^3*v^2) :
    b∣v ∧ ∀ p : ℕ, p.Prime → (p:ℤ)∣b → p%3=1 := by
  have dv : b∣v := by
    apply (Int.pow_dvd_pow_iff two_ne_zero).mp
    apply (hj.symm.pow_left (m:=2) |>.pow_right (n:=3)).dvd_of_dvd_mul_right
    exact ⟨c*b*v^2-3*J*u^2,by linear_combination e⟩
  refine ⟨dv,?_⟩
  obtain ⟨t,ht⟩ := dv
  subst v
  have p3 : b^3∣(J*t)^2+3*u^2 := by
    apply (hj.symm.pow_left (m:=3)).dvd_of_dvd_mul_right
    refine ⟨c*t^2,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 2 hb.ne')
    linear_combination e
  intro p hp hd
  have q : ¬(p:ℤ)∣u := by
    intro bad
    obtain ⟨f,g,hfg⟩ := hu
    apply (Nat.prime_iff_prime_int.mp hp).not_isUnit
    apply isUnit_of_dvd_one
    rw [←hfg]
    exact dvd_add (dvd_mul_of_dvd_right bad _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)
  exact split_norm hp q (dvd_trans (pow_dvd_pow_of_dvd hd 3) p3)

theorem rational_sum {s w : ℚ} {c : ℤ} (e : s*(s^2+3*w^2)=c) :
    s.den ∣ w.den ∧ ∀ p : ℕ, p.Prime → p∣s.den → p%3=1 := by
  have h : (s.num:ℚ)*(s.num^2*(w.den:ℚ)^2+3*(w.num:ℚ)^2*s.den^2)=
      c*(s.den:ℚ)^3*w.den^2 := by
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num]
    linear_combination (s.den:ℚ)^3*w.den^2*e
  have hi : s.num*(s.num^2*(w.den:ℤ)^2+3*w.num^2*(s.den:ℤ)^2)=
      c*(s.den:ℤ)^3*(w.den:ℤ)^2 := by exact_mod_cast h
  have r := divide_sum (by exact_mod_cast s.den_pos)
    s.isCoprime_num_den w.isCoprime_num_den hi
  exact ⟨by exact_mod_cast r.1,fun p hp hd => r.2 p hp (by exact_mod_cast hd)⟩

#print axioms rational_sum

end Return
end ThreeCubesResearch.NormPell.Trip
