import Dec27TripChamber

/-! Uniform height bounds independent of the difference denominator. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M g k S W : ℤ} (r : Grid n h A M g k S W)
include r

theorem Grid.num_bound : |A|^3 ≤ 8*n^2*|g|^3 := by
  have hn := r.level
  have ht := r.diff
  have c : |A^3| ≤ |8*n^2*g^3| := by
    exact Int.le_of_dvd (abs_pos.mpr (by positivity : 8*n^2*g^3 ≠ 0))
      ((abs_dvd _ _).mpr ((dvd_abs _ _).mpr r.numerator))
  rwa [abs_pow,abs_mul,abs_of_pos (by positivity : 0<8*n^2),abs_pow] at c

theorem Grid.diff_size : g^2 ≤ 69984*n^5*h := by
  have hn := r.level
  have hp : 1 ≤ h := r.pos
  by_cases hs : 3*n*k^2 < |S*g^2-3*n*k^2|
  · have h1 := le_self_pow₀ (show (1:ℤ) ≤ n from hn) (by decide : 5≠0)
    linarith only [(r.large hs).2,mul_le_mul_of_nonneg_right h1 r.pos.le,
      show 0 ≤ n*h from mul_nonneg hn.le r.pos.le]
  exact le_trans (r.small (not_lt.mp hs)).2 (le_mul_of_one_le_right (by positivity) hp)

theorem Grid.height : h ≤ 2519424*n^6 := by
  have hn := r.level
  have hp := r.pos
  by_cases ha : |A|^3 < n*h^3
  · exact r.chamber ha
  have m := pow_le_pow_left₀ (show 0 ≤ n*h^3 by positivity)
    (le_trans (not_lt.mp ha) r.num_bound) 2
  rw [mul_pow (8*n^2),←pow_mul |g|,show 3*2=6 by decide,
    Even.pow_abs (show Even 6 from ⟨3,rfl⟩) g] at m
  have j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg g) r.diff_size 3)
    (show 0 ≤ 64*n^4 by positivity)
  have b : h^3 ≤ 279936^3*n^17 := by
    refine le_of_mul_le_mul_left ?_ (show 0 < n^2*h^3 by positivity)
    linarith only [j,m]
  by_contra! bad
  have up := pow_lt_pow_left₀ bad (by positivity) (by decide : 3≠0)
  linarith only [b,up,pow_le_pow_right₀ (show (1:ℤ) ≤ n from hn) (by decide : 17≤18),
    show 0 ≤ n^18 by positivity]

#print axioms Grid.height

end Return
end ThreeCubesResearch.NormPell.Trip
