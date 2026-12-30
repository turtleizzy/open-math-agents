import Dec30NXSixUnit

/-! Individual local cubes for additional signed levels in the classes of twelve modulo twenty-seven. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Six

structure Split (w : ℤ) : Prop where
  cls : w%9=4
  odd : w%2=1
  six : ∃ r : ℤ, w∣r^2-6
  phi : ¬3∣w.natAbs.totient

variable {w n x : ℤ}

theorem Split.local (i : Split w) (c : IsCoprime x w) (h : 9∣x-1) : Local (3*w) x := by
  obtain ⟨u,a,b⟩ := every_unit i.phi c
  have cp : IsCoprime 3 w := ⟨-(w/3),1,by have := i.cls;omega⟩
  exact (three h).crt (away_cube a b cp) cp

theorem Split.mixed (i : Split w) :
    ∃ a b c d, Mixed (3*w) a b c d ∧ Full (3*w) a b c d := by
  obtain ⟨r,t⟩ := i.six
  obtain ⟨x,y,p⟩ := start i.cls t
  obtain ⟨f,g,u,v⟩ := p.align i.cls
  obtain ⟨h,j,k⟩ := residues v
  obtain ⟨a,b,c⟩ := u.coprime i.odd
  have m : A f g≠0 := by omega
  have l : B g≠0 := by omega
  have o : C f g≠0 := by omega
  have dn : D f g≠0 := by
    intro z
    have e := u.row.cube
    rw [z,zero_pow (by decide : (3:ℕ)≠0)] at e
    exact mul_ne_zero (mul_ne_zero m l) o e
  have q : C f g*D f g<0 := by
    rw [show C f g= -2*D f g by unfold C D;ring]
    nlinarith [sq_pos_of_ne_zero dn]
  have ca : IsCoprime (A f g) 3 := by
    obtain ⟨d,e⟩ := h
    exact ⟨1,-3*d,by linear_combination e⟩
  obtain ⟨s,z,e⟩ := ca.mul_right a
  exact ⟨_,_,_,_,⟨u.row,⟨s+z,z,z,by linear_combination e+z*u.row.level⟩,dn,q⟩,
    ⟨m,i.local a h⟩,⟨l,i.local b j⟩,o,i.local c k⟩

theorem Split.signed (i : Split w) (e : n=3*w ∨ n= -(3*w)) :
    ∃ a b c d, Mixed n a b c d ∧ Scaled (3*n) 1 a b c d := by
  obtain ⟨a,b,c,d,p,q⟩ := i.mixed
  rw [← scale_one] at q
  have s := q.tripled (dvd_mul_right _ _)
  rcases e with rfl|rfl
  · exact ⟨_,_,_,_,p,s⟩
  rw [mul_neg]
  exact ⟨_,_,_,_,p.minus,s.minus⟩

theorem Split.grid (i : Split w) (e : n=3*w ∨ n= -(3*w)) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,p,q⟩ := i.signed e
  rw [← scale_one]
  exact local_grid_of (by have := i.cls;omega) p q

#print Split
#check Split.grid
#print axioms Split.grid
end Toric.Six

end ThreeCubesResearch.NX
