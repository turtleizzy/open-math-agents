import Dec30NXJRow

/-! Ordering the new starting point for the conic construction. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

theorem full_sign {a b c d n : ℤ} (r : Row n a b c d) (g : Primitive a b c)
    (p : Full n a b c d) (l : a<0) (s : 0<b+c) :
    ∃ x y z, Mixed n x y z d ∧ Full n x y z d := by
  obtain ⟨h,j,k⟩ := p
  have dn : d≠0 := by
    intro e
    have z := r.cube
    rw [e,zero_pow (by decide : (3:ℕ)≠0)] at z
    exact mul_ne_zero (mul_ne_zero h.1 j.1) k.1 z
  obtain ⟨u,v,w,t⟩ := g
  rcases lt_or_gt_of_ne dn with e|e
  · rcases lt_or_ge 0 b with i|i
    · refine ⟨a,c,b,⟨⟨?_,?_⟩,⟨u,w,v,?_⟩,dn,mul_neg_of_pos_of_neg i e⟩,h,k,j⟩
      · linear_combination r.level
      · linear_combination r.cube
      linear_combination t
    exact ⟨a,b,c,⟨r,⟨u,v,w,t⟩,dn,mul_neg_of_pos_of_neg (by omega) e⟩,h,j,k⟩
  refine ⟨c,b,a,⟨⟨?_,?_⟩,⟨w,v,u,?_⟩,dn,mul_neg_of_neg_of_pos l e⟩,k,j,h⟩
  · linear_combination r.level
  · linear_combination r.cube
  linear_combination t

namespace Seven

theorem qsign {w : ℤ} (a : w≠0) : q w<0 ∧ q w<3*w := by
  unfold q Q t
  rcases lt_or_gt_of_ne a with h|h
  · have y : w^2≥ -w := by
      nlinarith [mul_nonneg (show 0≤ -w by omega) (show 0≤ -w-1 by omega)]
    constructor <;> linarith
  constructor <;> nlinarith

theorem start {w : ℤ} (i : w%9=7) :
    ∃ a b c d, Mixed (3*w) a b c d ∧ Full (3*w) a b c d := by
  obtain ⟨f,g,x⟩ := produce i
  obtain ⟨h,j,k⟩ := x.res
  have an : A w f≠0 := by omega
  have bn : B w g≠0 := by omega
  have cn : C w f g≠0 := by omega
  have fn : f≠0 := by intro e;apply an;simp [A,e]
  have fs : 1≤f^2 := by
    have y := sq_pos_of_ne_zero fn
    omega
  obtain ⟨a,b⟩ := qsign (w:=w) (by omega)
  have l : A w f≤q w := by
    unfold A
    nlinarith [mul_nonpos_of_nonpos_of_nonneg a.le (show 0≤f^2-1 by omega)]
  have m : 0<B w g+C w f g := by have := x.row.level;omega
  obtain ⟨y,v,z⟩ := x.local
  obtain ⟨a',b',c',o,t⟩ := full_sign x.row x.primitive ⟨⟨an,y⟩,⟨bn,v⟩,cn,z⟩ (by omega) m
  exact ⟨_,_,_,_,o,t⟩

#print axioms start
end Seven
end Toric

end ThreeCubesResearch.NX
