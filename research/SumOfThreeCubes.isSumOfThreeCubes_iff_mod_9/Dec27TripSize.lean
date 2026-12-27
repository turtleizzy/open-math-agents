import Dec27TripWindow

/-! Bounds for the difference and the reduced numerator of the third coordinate. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M t S W : ℤ} (r : Row n h A M t S W)
include r

theorem Row.short (hs : 3*n < |S*t^2-3*n|) :
    |M| * t^2 < 6*n*h := by
  obtain ⟨hl,hu⟩ := r.band hs
  have hn := r.level
  have hh := r.pos
  have hm := r.pair
  have q : 0 < M^2+3*h^2*t^2 := by positivity
  have mq : M < 0 := by
    refine lt_of_mul_lt_mul_right (a:=M^2+3*h^2*t^2) ?_ q.le
    linarith only [r.source,hl]
  rw [abs_of_neg mq]
  have e := congrArg (fun u : ℤ => u*t^2) r.source
  have p : 0 ≤ n*h^3*t^2 := by positivity
  refine lt_of_mul_lt_mul_right (a:=M^2+3*h^2*t^2) ?_ q.le
  linarith only [e,hu,p]

theorem Row.diff_size : t^2 ≤ 6*n*h := by
  by_cases hs : 3*n < |S*t^2-3*n|
  · have e : 1 ≤ |M| := Int.one_le_abs r.pair
    exact le_trans (le_mul_of_one_le_left (sq_nonneg t) e) (r.short hs).le
  have hp : 1 ≤ h := r.pos
  have hn := r.level
  have hc := mul_le_mul_of_nonneg_left hp hn.le
  have ht : 0 ≤ S*t^2 ∧ S*t^2 ≤ 6*n := by
    obtain ⟨l,u⟩ := abs_le.mp (not_lt.mp hs)
    omega
  have e : t^2 ≤ |S| * t^2 :=
    le_mul_of_one_le_left (sq_nonneg t) (Int.one_le_abs r.nonzero.1)
  have eq : |S| * t^2 = S*t^2 := by
    simpa only [abs_mul,abs_of_nonneg (sq_nonneg t)] using abs_of_nonneg ht.1
  linarith only [e,eq,ht.2,hc]

theorem Row.num_bound : |A|^3 ≤ 8*n^2*|t|^3 := by
  have hn := r.level
  have ht := r.diff
  have c : |A^3| ≤ |8*n^2*t^3| := by
    exact Int.le_of_dvd (abs_pos.mpr (by positivity : 8*n^2*t^3 ≠ 0))
      ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr r.term))
  rwa [abs_pow,abs_mul,abs_of_pos (by positivity : 0<8*n^2),abs_pow] at c

#print axioms Row.diff_size

end Return
end ThreeCubesResearch.NormPell.Trip
