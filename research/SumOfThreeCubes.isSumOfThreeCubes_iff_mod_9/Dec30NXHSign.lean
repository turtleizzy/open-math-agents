import Dec30NXHRow

/-! Choice of order and signs for the two high specializations. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.High
open Degree42

variable {n l p f g : ℤ}

theorem Frame.sign (h : Frame n l p f g) (hn : n≠0) :
    D (l*p*n) f g≠0 ∧ (C (l*p*n) f g*D (l*p*n) f g<0 ∨ Y l g*D (l*p*n) f g<0) := by
  let t := l*p*n
  have e : t=l*p*n := rfl
  have v : 0<V t := by unfold V;nlinarith [sq_nonneg (2*t-1)]
  have lp := h.lp
  have pp := h.pp
  have ln : 0<l := by omega
  have pn : 0<p := by omega
  have fn : f≠0 := by have := h.f9;omega
  have gn : g≠0 := by have := h.g9;omega
  have bp : 0<Y l g := by unfold Y;positivity
  have cn : C t f g≠0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
    (pow_ne_zero 2 v.ne')) fn) gn
  have q : V t*D t f g=t*C t f g := by unfold C D;ring
  have dn : D t f g≠0 := by
    intro r
    have tn : t≠0 := by unfold t;positivity
    rw [r,mul_zero] at q
    exact mul_ne_zero tn cn q.symm
  refine ⟨dn,?_⟩
  rcases lt_or_gt_of_ne hn with i|i
  · left
    have tn : t<0 := mul_neg_of_pos_of_neg (by positivity) i
    change C t f g*D t f g<0
    apply neg_of_mul_neg_right _ v.le
    rw [show V t*(C t f g*D t f g)=C t f g*(V t*D t f g) by ring,q,
      show C t f g*(t*C t f g)=t*(C t f g)^2 by ring]
    exact mul_neg_of_neg_of_pos tn (by positivity)
  right
  have tp : 0<t := by unfold t;positivity
  have a : n < X n l p f := by
    have u : 0<V t*f^2 := by positivity
    have r : n<p*n := by nlinarith
    have z : 1≤(p*n)^2 := by nlinarith
    have b : p*n≤(p*n)^3 := by
      rw [pow_succ]
      simpa using (mul_le_mul_of_nonneg_right z (show 0≤p*n by positivity))
    refine r.trans_le (b.trans ?_)
    change (p*n)^3≤(p*n)^3*(V t*f^2)
    nlinarith [mul_nonneg (show 0≤(p*n)^3 by positivity) (show 0≤V t*f^2-1 by omega)]
  have ck : C t f g<0 := by rw [e];have := h.row.level;omega
  have dk : D t f g<0 := neg_of_mul_neg_right (by rw [q];exact mul_neg_of_pos_of_neg tp ck) v.le
  exact mul_neg_of_pos_of_neg bp dk

theorem start (h : n%9=1 ∨ n%9=2) :
    ∃ a b c d, Mixed n a b c d ∧ Full (3*n) a b c d := by
  obtain ⟨l,p,f,g,q⟩ := frames h
  obtain ⟨dn,i⟩ := q.sign (by omega)
  obtain ⟨an,bn,cn⟩ := q.row.nz dn
  obtain ⟨x,y,z⟩ := q.both
  rcases i with u|v
  · exact ⟨_,_,_,_,⟨q.row,q.primitive,dn,u⟩,⟨an,x⟩,⟨bn,y⟩,cn,z⟩
  obtain ⟨u,i,j,e⟩ := q.primitive
  exact ⟨X n l p f,C (l*p*n) f g,Y l g,D (l*p*n) f g,
    ⟨⟨by linear_combination q.row.level,by linear_combination q.row.cube⟩,
      ⟨u,j,i,by linear_combination e⟩,dn,v⟩,⟨an,x⟩,⟨cn,z⟩,bn,y⟩

#print axioms Frame.sign
#print axioms start
end Toric.High

end ThreeCubesResearch.NX
