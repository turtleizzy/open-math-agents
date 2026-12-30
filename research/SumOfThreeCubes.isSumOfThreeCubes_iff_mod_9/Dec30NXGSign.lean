import Dec30NXGHybrid

/-! Every signed level congruent to minus one modulo nine has a mixed point in the prescribed local classes. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Rotation

variable {t f g : ℤ} {k : ℕ}

theorem State.sign (p : State t f g k) (h : 9 ∣ g-1) :
    D t f g≠0 ∧ (C t f g*D t f g<0 ∨ B g*D t f g<0) := by
  have hw : w t%9=8 := by unfold w;omega
  have wn : w t≠0 := by omega
  have v : 0<K t := by nlinarith [threeK t,sq_nonneg (2*w t-1)]
  have fn : f≠0 := by have := p.one;omega
  have gn : g≠0 := by omega
  have bp : 0<B g := by unfold B;positivity
  have cn : C t f g≠0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 v.ne')) fn) gn
  have e : 3*K t*D t f g=w t*C t f g := by unfold C D;ring
  have vp : 0<3*K t := by positivity
  have dn : D t f g≠0 := by
    intro r
    rw [r,mul_zero] at e
    exact mul_ne_zero wn cn e.symm
  refine ⟨dn,?_⟩
  rcases lt_or_gt_of_ne wn with l|l
  · left
    apply neg_of_mul_neg_right _ vp.le
    rw [show 3*K t*(C t f g*D t f g)=C t f g*(3*K t*D t f g) by ring,e,
      show C t f g*(w t*C t f g)=w t*(C t f g)^2 by ring]
    exact mul_neg_of_neg_of_pos l (by positivity)
  right
  have a : w t < A t f := by
    have q : 8≤w t := by omega
    have u : 0<K t*f^2 := by positivity
    have b : w t<(w t)^3 := by
      rw [pow_succ]
      simpa using (mul_lt_mul_of_pos_right (show 1<w t^2 by nlinarith) l)
    exact b.trans_le (by unfold A;nlinarith [mul_nonneg (show 0≤w t^3 by positivity) (show 0≤K t*f^2-1 by omega)])
  have ck : C t f g<0 := by have := p.row.level;omega
  have dn : D t f g<0 := neg_of_mul_neg_right (by rw [e];exact mul_neg_of_pos_of_neg l ck) vp.le
  exact mul_neg_of_pos_of_neg bp dn

theorem start (t : ℤ) :
    ∃ a b c d, Mixed (w t) a b c d ∧ Both (w t) 3 a b c d := by
  obtain ⟨k,_,f,g,p,h⟩ := nine t
  obtain ⟨dn,i⟩ := p.sign h
  obtain ⟨an,bn,cn⟩ := p.row.nz dn
  obtain ⟨l,m,r⟩ := p.tame
  obtain ⟨x,y,z⟩ := p.ram h
  rcases i with u|v
  · exact ⟨_,_,_,_,⟨p.row,p.primitive,dn,u⟩,⟨an,x,l⟩,⟨bn,y,m⟩,cn,z,r⟩
  obtain ⟨u,i,j,e⟩ := p.primitive
  exact ⟨A t f,C t f g,B g,D t f g,
    ⟨⟨by linear_combination p.row.level,by linear_combination p.row.cube⟩,
      ⟨u,j,i,by linear_combination e⟩,dn,v⟩,⟨an,x,l⟩,⟨cn,z,r⟩,bn,y,m⟩

#print axioms State.sign
#print axioms start
end Toric.Rotation

end ThreeCubesResearch.NX
