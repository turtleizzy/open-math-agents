import Dec30NXTGapScale

/-! Repeated cube classes at one negative ratio must be separated by at least a quintic power. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n a b c d A B C D u v : ℤ}

theorem Mixed.same_sign (p : Mixed n a b c d) (h : a*d<0) : 0<a*c := by
  have dn := p.dn
  apply pos_of_mul_pos_left _ (sq_nonneg d)
  rw [show a*c*d^2=a*d*(c*d) by ring]
  exact mul_pos_of_neg_of_neg h p.sign

theorem quintic_gap (p : Mixed n a b c d) (q : Mixed n A B C D)
    (hn : n≠0) (hu : u<0) (hv : 0<v)
    (r : v*d=u*c) (s : v*D=u*C)
    (aa : a*d<0) (bb : A*D<0) (diff : C≠c)
    (oo : |c| ≤ |C|) (same : Trivial (a*C) (A*c)) :
    729*(-u)^3*|c|^5 ≤ v^9*n^6*|C| := by
  have e := p.eqn r
  have f := q.eqn s
  have t : 0 < a*C*(A*c) := by
    rw [show a*C*(A*c)=a*c*(A*C) by ring]
    exact mul_pos (p.same_sign aa) (q.same_sign bb)
  have cn := (p.row.nz p.dn).2.2
  have Cn := (q.row.nz q.dn).2.2
  have hr : 0 < |c*C| := by positivity
  have hz : C-c≠0 := sub_ne_zero.mpr diff
  have un : 0 < -u := neg_pos.mpr hu
  have l := cross p.row q.row e f
  have ne : a*C≠A*c := by
    intro h
    have z : v^3*n*(C-c)*(a*C*(A*c))≠0 := by positivity
    exact z (by rw [l,h,sub_self,zero_mul])
  obtain ⟨i,j,k,w⟩ := same.gap t ne
  have z := size e f (by positivity) k hr
  have m := scale_gap t (by positivity) (by positivity) hr z w l
  have b := scale_fifth (by positivity) Cn oo m
  rwa [show v^9=(v^3)^3 by ring]

#print axioms quintic_gap

end Toric

end ThreeCubesResearch.NX
