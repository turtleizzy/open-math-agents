import Dec26PellClasses

/-! The rational duplication map strictly increases the reduced
denominator except above the abscissa one. -/
namespace ThreeCubesResearch.PellReturn

theorem small_duplication {a b : ℤ} (ha : 0 < a) (hb : 0 < b)
    (h : a^2-3*a*b+3*b^2 ≤ 9)
    (hd : 4*a*(a^2-3*a*b+3*b^2) ∣ (a^2-3*b^2)^2) : a=b ∨ a=3*b := by
  have ha' : a ≤ 6 := by nlinarith [sq_nonneg (a-2*b)]
  have hb' : b ≤ 3 := by nlinarith [sq_nonneg (2*a-3*b)]
  revert hd
  interval_cases a <;> interval_cases b <;> decide

theorem duplication_num {a b : ℤ} (ha : 0 < a) (hb : 0 < b) (cp : IsCoprime a b)
    (hd : 4*a*(a^2-3*a*b+3*b^2) ∣ (a^2-3*b^2)^2) : a=b ∨ a=3*b := by
  let D := a^2-3*a*b+3*b^2
  have db : IsCoprime D b := by
    rw [show D=a^2+(-3*a+3*b)*b by dsimp [D];ring]
    exact cp.pow_left.add_mul_right_left _
  have dc : IsCoprime D (a-2*b) := by
    have d : IsCoprime b (a-2*b) := by
      rw [show a-2*b=a+b*(-2) by ring]
      exact (cp.add_mul_left_left _).symm
    rw [show D=b^2+(a-2*b)*(a-b) by dsimp [D];ring]
    exact d.pow_left.add_mul_left_left _
  have d9 : D ∣ 9 := by
    apply (db.mul_right dc).pow_right.dvd_of_dvd_mul_right (z:=(b*(a-2*b))^2)
    have hh : D ∣ (a^2-3*b^2)^2 := dvd_trans (dvd_mul_left _ (4*a)) hd
    obtain ⟨m,hm⟩ := hh
    refine ⟨m+D-2*(a^2-3*b^2),?_⟩
    dsimp [D] at *
    linear_combination hm
  exact small_duplication ha hb (Int.le_of_dvd (by decide) d9) hd

theorem duplication_den {a b m k : ℤ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k)
    (cp : IsCoprime a b)
    (h : 4*m*a*b*(a^2-3*a*b+3*b^2)=k*(a^2-3*b^2)^2)
    (hkb : k ≤ b) : a=b ∨ a=3*b := by
  have cs : IsCoprime b (a^2-3*b^2) := by
    rw [show a^2-3*b^2=a^2+b*(-3*b) by ring]
    exact (cp.pow_left.add_mul_left_left _).symm
  have dbk := cs.pow_right.dvd_of_dvd_mul_right
    (show b ∣ k*(a^2-3*b^2)^2 by rw [←h];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have kb := le_antisymm hkb (Int.le_of_dvd hk dbk)
  subst k
  refine duplication_num ha hb cp ⟨m,?_⟩
  apply mul_left_cancel₀ hb.ne'
  linear_combination -h

theorem denominator_step {x X : ℚ} (hx : 0 < x) (hX : X≠1)
    (h : 4*X*x*(x^2-3*x+3)=(x^2-3)^2) : x.den < X.den := by
  by_contra! le
  have he : 4*X.num*x.num*(x.den:ℤ)*(x.num^2-3*x.num*x.den+3*(x.den:ℤ)^2)=
      (X.den:ℤ)*(x.num^2-3*(x.den:ℤ)^2)^2 := by
    apply Rat.intCast_inj.mp
    push_cast
    rw [←Rat.mul_den_eq_num,←Rat.mul_den_eq_num]
    linear_combination (X.den:ℚ)*(x.den:ℚ)^4*h
  have hv := duplication_den (Rat.num_pos.mpr hx) (by exact_mod_cast x.den_pos)
    (by exact_mod_cast X.den_pos) x.isCoprime_num_den he (by exact_mod_cast le)
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  rcases hv with hv|hv
  · have he' : x=1 := by
      apply mul_right_cancel₀ hd
      rw [Rat.mul_den_eq_num,one_mul]
      exact_mod_cast hv
    rw [he'] at h
    apply hX
    linarith
  · have he' : x=3 := by
      apply mul_right_cancel₀ hd
      rw [Rat.mul_den_eq_num]
      exact_mod_cast hv
    rw [he'] at h
    apply hX
    linarith

#print axioms denominator_step

end ThreeCubesResearch.PellReturn
