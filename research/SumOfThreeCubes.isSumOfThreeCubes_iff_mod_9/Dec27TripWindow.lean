import Dec27TripClear

/-! A long input denominator forces the source into a narrow interval. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M t S W : ℤ} (r : Row n h A M t S W)
include r

theorem Row.shift :
    delta n h A M t*(S*t^2-3*n) = -3*n^2*h*(3*M^2+h^2*t^2) := by
  have e := r.add
  unfold delta at e ⊢
  linear_combination t^2*e

theorem Row.shift_bound (hh : 12*n < h) : 3*n < |S*t^2-3*n| := by
  have e := r.nonzero.2
  have ha : h ≤ |4*(S*t^2-3*n)| :=
    Int.le_of_dvd (abs_pos.mpr (mul_ne_zero (by decide) (sub_ne_zero.mpr e)))
      ((dvd_abs _ _).mpr r.residue)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<4)] at ha
  omega

theorem Row.band (hh : 3*n < |S*t^2-3*n|) :
    n*h^3 < A^3 ∧ 2*(A^3-n*h^3)*t^2 < n*h*(3*M^2+h^2*t^2) := by
  have hn := r.level
  have hp := r.pos
  have hm := r.pair
  have ht := r.diff
  have e := congrArg (fun k : ℤ => |k|) r.shift
  rw [abs_mul,abs_of_neg (by nlinarith only
    [show 0 < 3*n^2*h*(3*M^2+h^2*t^2) by positivity] :
      -3*n^2*h*(3*M^2+h^2*t^2) < 0)] at e
  have hd : |delta n h A M t| < n*h*(3*M^2+h^2*t^2) := by
    by_contra! hno
    have k := mul_lt_mul_of_pos_left hh
      (show 0 < n*h*(3*M^2+h^2*t^2) by positivity)
    have j := mul_le_mul_of_nonneg_right hno (abs_nonneg (S*t^2-3*n))
    linarith only [k,j,e]
  obtain ⟨l,u⟩ := abs_lt.mp hd
  unfold delta at l u
  refine ⟨lt_of_mul_lt_mul_right (a:=t^2) ?_ (sq_nonneg _), ?_⟩
  · linarith only [u]
  · linarith only [l]

#print axioms Row.band

end Return
end ThreeCubesResearch.NormPell.Trip
