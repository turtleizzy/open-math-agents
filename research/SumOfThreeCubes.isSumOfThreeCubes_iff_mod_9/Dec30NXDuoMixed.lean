import Dec30NXDuodecic

/-! Primitivity and signs in degree twelve. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree12

variable {n u s : ℤ}

theorem Frame.prim (p : Frame n u s) : Primitive (A n u) (B n s) (C n u s) := by
  obtain ⟨k,hk⟩ := p.residues.1
  exact ⟨4-k,-k,-k,by linear_combination hk-k*p.row.level⟩

theorem tv (n : ℤ) : 0<T n*V n := by
  unfold T V
  rcases lt_or_ge n 0 with h|h
  · exact mul_pos_of_neg_of_neg (by omega) (by omega)
  exact mul_pos (by omega) (by omega)

theorem r_pos (n : ℤ) : 0<R n := by
  unfold R
  rcases lt_or_ge n 0 with h|h
  · have t : 0≤n^3*(n+1) := mul_nonneg_of_nonpos_of_nonpos
      (by rw [show n^3=n*n^2 by ring]; exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _))
      (by omega)
    nlinarith only [h,t,sq_nonneg n,sq_nonneg (n^2)]
  have q : 0≤n^3 := by positivity
  nlinarith only [q,sq_nonneg (n^2),sq_nonneg (14*n-1)]

theorem Frame.mixed (p : Frame n u s) :
    Mixed n (A n u) (B n s) (C n u s) (D n u s) := by
  have h := p.left
  have i := p.right
  have un : u≠0 := by omega
  have hn : n≠0 := by omega
  have sn : s≠0 := by
    rcases lt_or_gt_of_ne hn with l|l
    · have t : 0≤n^2*(-n-1) := mul_nonneg (sq_nonneg _) (by omega)
      nlinarith only [i,l,t,sq_nonneg n]
    have r : 0<n^3 := by positivity
    nlinarith only [i,show 1≤n by omega,r,sq_nonneg n]
  have q := tv n
  have tn : T n ≠ 0 := left_ne_zero_of_mul q.ne'
  have vn : V n ≠ 0 := right_ne_zero_of_mul q.ne'
  have r := r_pos n
  have dn : D n u s≠0 := by unfold D; positivity
  refine ⟨p.row,p.prim,dn,?_⟩
  rw [show C n u s*D n u s =
    -(T n*V n)*(20736*n^4*u^2*V n^2*R n*s^2) by unfold C D W;ring]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos q) (by positivity)

#print axioms Frame.prim
#print axioms Frame.mixed

end Toric.Degree12

end ThreeCubesResearch.NX
