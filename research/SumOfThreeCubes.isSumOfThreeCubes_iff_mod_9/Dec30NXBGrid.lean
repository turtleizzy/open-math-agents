import Dec30NXBUnit

/-! A slope of two fifths gives a full grid for a further family of levels in the remaining classes. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric.Binary

variable {w n : ℤ}

theorem Split.mixed (i : Split w) :
    ∃ a b c d, Mixed (3*w) a b c d ∧ Full (3*w) a b c d := by
  obtain ⟨r,t⟩ := i.sq
  obtain ⟨u,v,e,x,y,p⟩ := start i.cls t
  obtain ⟨f,g,q,h⟩ := p.align i.cls
  obtain ⟨j,k,l,m,z⟩ := q.positive (residues h)
  obtain ⟨s,t,r⟩ := m
  obtain ⟨a,b,c⟩ := l.coprime i.five
  have m : A u e j≠0 := by omega
  have n : B v e k≠0 := by omega
  have o : C e j k≠0 := by omega
  have q := l.mixed_sign z
  have dn : D e j k≠0 := by rintro h;rw [h,mul_zero] at q;exact lt_irrefl _ q
  have ca : IsCoprime (A u e j) 3 := by
    obtain ⟨d,p⟩ := s
    exact ⟨1,-3*d,by linear_combination p⟩
  have bb : Local w (B v e k) := by
    rw [show B v e k=2^3*(e*v*k^2) by unfold B;ring]
    exact (i.local b).scale 2
  obtain ⟨d,h,wit⟩ := ca.mul_right a
  exact ⟨_,_,_,_,⟨l.row,⟨h,h,d+h,by linear_combination wit+h*l.row.level⟩,dn,q⟩,
    ⟨o,(three r).crt (i.local c) i.tri⟩,⟨n,(three t).crt bb i.tri⟩,
    m,(three s).crt (i.local a) i.tri⟩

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
#print axioms Split.mixed
end Toric.Binary

end ThreeCubesResearch.NX
