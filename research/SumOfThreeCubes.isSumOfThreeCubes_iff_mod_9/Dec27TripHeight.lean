import Dec27TripSize

/-! An effective bound for every nontrivial input with integral pair difference. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M t S W : ℤ} (r : Row n h A M t S W)
include r

theorem Row.high_num : A^6 ≤ 13824*n^7*h^3 := by
  have low := pow_le_pow_left₀ (show 0 ≤ |A|^3 by positivity) r.num_bound 2
  have high := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sq_nonneg t) r.diff_size 3) (show 0 ≤ 64*n^4 by positivity)
  rw [mul_pow,←pow_mul,←pow_mul,show 3*2=6 by decide,
    Even.pow_abs (show Even 6 from ⟨3,rfl⟩) A, Even.pow_abs (show Even 6 from ⟨3,rfl⟩) t] at low
  linarith only [low,high]

theorem Row.height : h^3 < 13824*n^5 := by
  have hn := r.level
  have hp := r.pos
  by_cases hh : 12*n < h
  · have b := (r.band (r.shift_bound hh)).1
    have g := pow_lt_pow_left₀ b (by positivity) (by decide : 2 ≠ 0)
    refine lt_of_mul_lt_mul_left (a:=n^2*h^3) ?_ (by positivity)
    linarith only [g,r.high_num]
  have g := pow_le_pow_left₀ hp.le (not_lt.mp hh) 3
  have k := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (show (1:ℤ) ≤ n from hn) (n:=2)) (show 0 ≤ n^3 by positivity)
  linarith only [k,g,show 0<n^3 by positivity]

theorem Row.all_bounds :
    h^3 < 13824*n^5 ∧ t^2 ≤ 6*n*h ∧ |A|^3 ≤ 8*n^2*|t|^3 ∧
      |M|^3 ≤ 4*(n*h^3+|A|^3) := by
  refine ⟨r.height,r.diff_size,r.num_bound,?_⟩
  have hm := r.pair
  have hh := r.pos
  have hn := r.level
  have e := congrArg (fun a : ℤ => |a|) r.source
  rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<4),
    abs_of_pos (by positivity : 0<M^2+3*h^2*t^2)] at e
  have u := abs_sub (n*h^3) (A^3)
  rw [abs_of_pos (by positivity : 0<n*h^3),abs_pow] at u
  have l : |M|^3 = |M| * M^2 := by
    rw [show 3=2+1 by decide,pow_succ,sq_abs,mul_comm]
  linarith only [e,l,u,show 0 ≤ |M| * h^2*t^2 by positivity]

#print axioms Row.all_bounds

end Return
end ThreeCubesResearch.NormPell.Trip
