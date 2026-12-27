import Dec27TripPrimitive

/-! A height inequality covering all signs and all input denominators. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n A h g k T S W : ℤ} (r : Shift n A h g k T S W)
include r

theorem Shift.height (ht : T≠0) :
    A^6*(n*h^3-A^3)^2 ≤ 12*n^5*|T|^3 := by
  have hn := r.level
  have hg := r.diff
  obtain ⟨R,he,hd⟩ := r.primitive
  have hr : R≠0 := by
    intro bad
    rw [bad,mul_zero] at he
    exact (by positivity : n*g*T≠0) he.symm
  have uh := Int.le_of_dvd (abs_pos.mpr (by positivity : 2*n*R≠0))
    ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr hd))
  have u := pow_le_pow_left₀ (abs_nonneg _) uh 2
  rw [sq_abs,sq_abs] at u
  have v := Int.le_of_dvd (abs_pos.mpr (by positivity : 3*n*T≠0))
    ((dvd_abs _ _).mpr r.divides.1)
  rw [abs_mul,abs_of_pos (by positivity : 0<3*n)] at v
  calc
    _ ≤ 4*n^2*((n*h^3-A^3)*R)^2 := by
      linarith only [mul_le_mul_of_nonneg_right u (sq_nonneg (n*h^3-A^3))]
    _ = 4*n^4*g^2*|T|^2 := by rw [he,sq_abs];ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤ n^4*|T|^2 by positivity)]

#print axioms Shift.height

end Return
end ThreeCubesResearch.NormPell.Trip
