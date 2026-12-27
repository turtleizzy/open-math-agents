import Dec27TripShift

/-! Two estimates for the numerator of a rational difference. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M g k S W : ℤ} (r : Grid n h A M g k S W)
include r

theorem Grid.large (hs : 3*n*k^2 < |S*g^2-3*n*k^2|) :
    n*h^3 < A^3 ∧ g^2 < 9216*n*h := by
  have hn := r.level
  have hp := r.pos
  have hk := r.den
  have hm := r.pair
  have e := congrArg (fun y : ℤ => |y|) r.shift
  rw [abs_mul,abs_of_neg (by linarith only
    [show 0<3*n^2*h*k^2*(3*M^2*k^2+h^2*g^2) by positivity] :
      -3*n^2*h*k^2*(3*M^2*k^2+h^2*g^2)<0)] at e
  have hd : |disc n h A M g k| < n*h*(3*M^2*k^2+h^2*g^2) := by
    by_contra! hno
    have c := mul_lt_mul_of_pos_left hs
      (show 0 < n*h*(3*M^2*k^2+h^2*g^2) by positivity)
    have j := mul_le_mul_of_nonneg_right hno (abs_nonneg (S*g^2-3*n*k^2))
    linarith only [c,j,e]
  obtain ⟨l,u⟩ := abs_lt.mp hd
  unfold disc at l u
  have hu : n*h^3 < A^3 := by
    refine lt_of_mul_lt_mul_right (a:=g^2) ?_ (sq_nonneg g)
    linarith only [u]
  refine ⟨hu,?_⟩
  have p : 0<M^2*k^2+3*h^2*g^2 := by positivity
  have ml : M<0 := by
    refine lt_of_mul_lt_mul_right (a:=M^2*k^2+3*h^2*g^2) ?_ p.le
    linarith only [r.source,mul_lt_mul_of_pos_right hu (sq_pos_of_ne_zero hk.ne')]
  have t : |M| * g^2 < 6*n*h*k^2 := by
    rw [abs_of_neg ml]
    refine lt_of_mul_lt_mul_right (a:=M^2*k^2+3*h^2*g^2) ?_ p.le
    linarith only [mul_lt_mul_of_pos_right l (sq_pos_of_ne_zero hk.ne'),
      congrArg (fun x : ℤ => x*g^2) r.source,show 0 ≤ n*h^3*g^2*k^2 by positivity]
  refine lt_of_mul_lt_mul_right (a:=k^2) ?_ (sq_nonneg k)
  linarith only [t,mul_le_mul_of_nonneg_right r.k_nonzero.1 (sq_nonneg g)]

theorem Grid.small (hs : |S*g^2-3*n*k^2| ≤ 3*n*k^2) :
    h ≤ 12*n*k^2 ∧ g^2 ≤ 69984*n^5 := by
  refine ⟨le_of_not_gt (fun h => (r.shift_large h).not_ge hs),?_⟩
  obtain ⟨l,u⟩ := abs_le.mp hs
  have k : |S| * g^2 ≤ 6*n*k^2 := by
    have m : |S*g^2| ≤ 6*n*k^2 := by
      rw [abs_of_nonneg (show 0 ≤ S*g^2 by linarith only [l])]
      linarith only [u]
    rwa [abs_mul,abs_of_nonneg (sq_nonneg g)] at m
  refine le_of_mul_le_mul_left ?_ (sq_pos_of_ne_zero r.den.ne')
  linarith only [mul_le_mul_of_nonneg_left k (show 0≤11664*n^4 by positivity),
    mul_le_mul_of_nonneg_right r.k_nonzero.2 (sq_nonneg g)]

#print axioms Grid.large
#print axioms Grid.small

end Return
end ThreeCubesResearch.NormPell.Trip
