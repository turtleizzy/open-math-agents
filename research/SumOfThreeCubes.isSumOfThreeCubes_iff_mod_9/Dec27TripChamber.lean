import Dec27TripBranches

/-! Bound in the chamber of a small third coordinate. -/
namespace ThreeCubesResearch.NormPell.Trip
namespace Return

variable {n h A M g k S W : ℤ} (r : Grid n h A M g k S W)
include r

theorem Grid.chamber (ha : |A|^3 < n*h^3) :
    h ≤ 2519424*n^6 := by
  have hn := r.level
  have hp := r.pos
  have hk := r.den
  have hm := r.pair
  have hb : A^3 < n*h^3 ∧ -(n*h^3) < A^3 := by
    rw [←abs_pow] at ha
    exact (abs_lt.mp ha).symm
  have hs : 0<M := by
    refine pos_of_mul_pos_left ?_ (show 0≤M^2*k^2+3*h^2*g^2 by positivity)
    rw [r.source]
    have he := sub_pos.mpr hb.1
    positivity
  have hm' : M ≤ 2*n*h := by
    by_contra! hu
    have he := pow_lt_pow_left₀ hu (by positivity) (by decide : 3≠0)
    have hf := mul_le_mul_of_nonneg_right
      (show n ≤ n^3 from le_self_pow₀ (show (1:ℤ) ≤ n from hn) (by decide : 3 ≠ 0))
      (show 0 ≤ h^3*k^2 by positivity)
    linarith only [r.source,hf,mul_lt_mul_of_pos_right hb.2 (sq_pos_of_ne_zero hk.ne'),
      mul_lt_mul_of_pos_right he (sq_pos_of_ne_zero hk.ne'),
      show 0 ≤ M*h^2*g^2 by positivity]
  have q : n*h^3 < 5*n*h^3-4*A^3 := by linarith only [hb.1]
  have he := r.add
  unfold disc at he
  have hd : 0 < 3*n*h*M^2*k^2+(5*n*h^3-4*A^3)*g^2 := by
    have := lt_trans (by positivity : 0<n*h^3) q
    positivity
  have hS : 0 < S := by
    refine pos_of_mul_pos_left ?_ hd.le
    rw [he]
    have := sub_pos.mpr hb.1
    positivity
  have hsm : S*h ≤ 9*M := by
    refine le_of_mul_le_mul_right ?_ hd
    linarith only [congrArg (fun x : ℤ => x*h) he,
      congrArg (fun x : ℤ => x*(3*n*h)) r.source,
      mul_le_mul_of_nonneg_right q.le (show 0≤M*g^2 by positivity),
      show 0≤n*h*M^3*k^2 by positivity]
  have ht : S ≤ 18*n := by
    refine le_of_mul_le_mul_right ?_ hp
    linarith only [hm',hsm]
  have hsmall : |S*g^2-3*n*k^2| ≤ 3*n*k^2 := by
    by_contra! hmuch
    exact hb.1.not_ge (r.large hmuch).1.le
  have kf := r.k_nonzero.2
  rw [abs_of_pos hS] at kf
  have kg : k^2 ≤ 209952*n^5 := by
    linarith only [kf,mul_le_mul_of_nonneg_left ht (show 0≤n^4 by positivity)]
  linarith only [(r.small hsmall).1,mul_le_mul_of_nonneg_left kg hn.le]

#print axioms Grid.chamber

end Return
end ThreeCubesResearch.NormPell.Trip
