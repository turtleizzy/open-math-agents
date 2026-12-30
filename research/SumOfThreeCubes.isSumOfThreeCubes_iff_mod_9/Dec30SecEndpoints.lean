import Dec30SecDivisors

/-! Nonzero endpoint coefficients for every n still requiring a triple. -/
namespace ThreeCubesResearch.SecantMap

set_option maxHeartbeats 650000

theorem top_ne {s : ℤ} (hs : s≠0) (u : ℤ) : top s u≠0 := by
  intro he
  have h : s^3+4*u^3=0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
  have d : 2 ∣ s^3 := ⟨-2*u^3,by linear_combination h⟩
  obtain ⟨a,ha⟩ := Int.prime_two.dvd_of_dvd_pow d
  rw [ha] at h
  have e : 2 ∣ u^3 := ⟨-a^3,by linarith⟩
  obtain ⟨b,hb⟩ := Int.prime_two.dvd_of_dvd_pow e
  rw [hb] at h
  have hn : a≠0 := by omega
  apply top_ne hn b
  unfold top
  linarith
termination_by s.natAbs
decreasing_by omega

theorem low_ne {n : ℤ} (ht : ¬∃ x y : ℤ, x^3+y^3=n) (s : ℤ) :
    low n s≠0 := by
  have hn : n≠0 := by rintro rfl;exact ht ⟨0,0,by norm_num⟩
  intro h
  have he : 4*n-s^3=0 := (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hn))
  obtain ⟨a,ha⟩ := Int.prime_two.dvd_of_dvd_pow (show 2 ∣ s^3 from
    ⟨2*n,by linarith⟩)
  rw [ha] at he
  exact ht ⟨a,a,by linarith⟩

theorem bounds {n s l u : ℤ} {z : ℚ} (hs : s≠0)
    (ht : ¬∃ x y : ℤ, x^3+y^3=n) (hi : ImageAt n s l u z) :
    z.num^2≤ |low n s| ∧ (z.den:ℤ)^2≤ |top s u| := by
  obtain ⟨a,b⟩ := image_squares hs hi
  exact ⟨Int.le_of_dvd (abs_pos.mpr (low_ne ht s)) ((dvd_abs ..).mpr a),
    Int.le_of_dvd (abs_pos.mpr (top_ne hs u)) ((dvd_abs ..).mpr b)⟩

#print axioms bounds

end ThreeCubesResearch.SecantMap
