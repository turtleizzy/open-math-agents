import Dec27TripBaseHeight

/-! Bounding the difference denominator and the pair sum. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M g k S W : ℤ} (r : Grid n h A M g k S W)
include r

theorem Grid.den_size : k ≤ 16*(A^6+(n*h^3)^2) := by
  have hn := r.level
  have hp := r.pos
  have p : 0 < -beta (A^3) (n*h^3) := by
    unfold beta
    linarith only [sq_nonneg (A^3-n*h^3),sq_nonneg (A^3),
      show 0 < (n*h^3)^2 by positivity]
  have e := Int.le_of_dvd p (dvd_neg.mpr r.denominator)
  unfold beta at e
  linarith only [e,sq_nonneg (A^3+n*h^3),sq_nonneg (A^3),sq_nonneg (n*h^3)]

theorem Grid.sum_size : |M|^3 ≤ 4*(n*h^3+|A|^3) := by
  have hm := r.pair
  have hh := r.pos
  have hn := r.level
  have hk := r.den
  have e := congrArg (fun a : ℤ => |a|) r.source
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<4),
    abs_of_pos (by positivity : 0<M^2*k^2+3*h^2*g^2),abs_of_nonneg (sq_nonneg k)] at e
  have u := abs_sub (n*h^3) (A^3)
  rw [abs_of_pos (by positivity : 0<n*h^3),abs_pow] at u
  have l : |M|^3 = |M| * M^2 := by
    rw [show 3=2+1 by decide,pow_succ,sq_abs,mul_comm]
  rw [l]
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_ne_zero hk.ne')
  linarith only [e,mul_le_mul_of_nonneg_right u (sq_nonneg k),
    show 0 ≤ |M| * h^2*g^2 by positivity]

#print axioms Grid.sum_size
#print axioms Grid.den_size

end Return
end ThreeCubesResearch.NormPell.Trip
