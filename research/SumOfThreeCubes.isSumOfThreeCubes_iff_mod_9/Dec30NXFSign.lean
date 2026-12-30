import Dec30NXFMatch

/-! The degree forty-two seed admits an ordering with a negative ratio, with a separate starting point at level three. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Degree42

variable {w f g s : ℤ}

theorem Data.sign (d : Data w f g) (nw : w≠1) :
    D w f g≠0 ∧ (C w f g*D w f g<0 ∨ B g*D w f g<0) := by
  have hw := d.hw
  have wn : w≠0 := by omega
  have vp : 0<V w := by unfold V;nlinarith [sq_nonneg (2*w-1)]
  have fn : f≠0 := by have := d.r;omega
  have gn : g≠0 := by have := d.s;omega
  have bp : 0<B g := by unfold B;positivity
  have cn : C w f g≠0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 vp.ne')) fn) gn
  have e : V w*D w f g=w*C w f g := by unfold C D;ring
  refine ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr wn) vp.ne') fn) gn,?_⟩
  rcases lt_or_gt_of_ne wn with h|h
  · left
    apply neg_of_mul_neg_right _ vp.le
    rw [show V w*(C w f g*D w f g)=C w f g*(V w*D w f g) by ring,e,
      show C w f g*(w*C w f g)=w*(C w f g)^2 by ring]
    exact mul_neg_of_neg_of_pos h (by positivity)
  right
  have a : 3*w < A w f := by
    have q : 4≤w := by omega
    have u : 0<V w*f^2 := by positivity
    have b : 3*w<w^3 := by
      rw [pow_succ]
      exact mul_lt_mul_of_pos_right (by nlinarith) h
    exact b.trans_le (by unfold A;nlinarith [mul_nonneg (show 0≤w^3 by positivity) (show 0≤V w*f^2-1 by omega)])
  have ck : C w f g<0 := by have := d.row.level;omega
  have dn : D w f g<0 := neg_of_mul_neg_right (by rw [e]; exact mul_neg_of_pos_of_neg h ck) vp.le
  exact mul_neg_of_pos_of_neg bp dn

theorem start (hw : w%3=1) (t : Scale w s) :
    ∃ a b c d, Mixed (3*w) a b c d ∧ Full (3*w) (s*a) (s*b) (s*c) d := by
  by_cases nw : w=1
  · subst w
    have m : Mixed (3*1) 64 (-125) 64 (-80) :=
      ⟨⟨by norm_num,by norm_num⟩,⟨42,43,42,by norm_num⟩,by norm_num,by norm_num⟩
    have u : Local (3*1) s := by simpa using three (x:=s) (by have := t.near;norm_num at this;exact this)
    have l : Local (3*1) (s*64) := u.mul (by convert Local.exact_cube 4 (3*1) using 1;norm_num)
    have r : Local (3*1) (s*(-125)) :=
      u.mul (by convert Local.exact_cube (-5) (3*1) using 1;norm_num)
    have q : s≠0 := by have := t.near;norm_num at this;omega
    exact ⟨_,_,_,_,m,⟨by positivity,l⟩,⟨by positivity,r⟩,by positivity,l⟩
  obtain ⟨f,g,h⟩ := data hw
  obtain ⟨dn,k⟩ := h.sign nw
  obtain ⟨an,bn,cn⟩ := h.row.nz dn
  obtain ⟨a,b,c⟩ := h.cover t
  have sn : s≠0 := by
    obtain ⟨u,hu⟩ := t.near
    intro p
    have e : 3 ∣ w^2 := ⟨-3*u,by omega⟩
    have := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow e
    omega
  rcases k with i|j
  · exact ⟨_,_,_,_,⟨h.row,h.primitive,dn,i⟩,
      ⟨mul_ne_zero sn an,a⟩,⟨mul_ne_zero sn bn,b⟩,mul_ne_zero sn cn,c⟩
  obtain ⟨i,k,l,p⟩ := h.primitive
  exact ⟨A w f,C w f g,B g,D w f g,
    ⟨⟨by linear_combination h.row.level,by linear_combination h.row.cube⟩,
      ⟨i,l,k,by linear_combination p⟩,dn,j⟩,
    ⟨mul_ne_zero sn an,a⟩,⟨mul_ne_zero sn cn,c⟩,mul_ne_zero sn bn,b⟩

#print axioms Data.sign
#print axioms start
end Toric.Degree42

end ThreeCubesResearch.NX
