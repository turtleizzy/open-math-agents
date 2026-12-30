import Dec30NXFStable

/-! The degree forty-two identity gives dense families of locally admissible primitive integral points on the toric cubic. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n w s : ℤ}

theorem scaled_start (h : n=3*w ∨ n= -(3*w)) (hw : w%3=1) (t : Degree42.Scale w s) :
    ∃ a b c d, Mixed n a b c d ∧ Scaled n s a b c d := by
  obtain ⟨a,b,c,d,p,q⟩ := Degree42.start hw t
  have u : Scaled (3*w) s a b c d := q
  rcases h with rfl|rfl
  · exact ⟨_,_,_,_,p,u⟩
  exact ⟨_,_,_,_,p.minus,u.minus⟩

theorem scaled_grid_of (h : n=3*w ∨ n= -(3*w)) (hw : w%3=1) (t : Degree42.Scale w s) :
    Grid n (Scaled n s) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Scaled n s a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,p,q⟩ := scaled_start h hw t
  have dn : 3 ∣ n := by omega
  have nz : n≠0 := by omega
  have st := scaled_stable dn nz s
  exact ⟨grid_of p nz st q,grid_free_of p nz st q⟩

theorem once_w (h : 3 ∣ n) (k : ¬9 ∣ n) :
    ∃ w : ℤ, (n=3*w ∨ n= -(3*w)) ∧ w%3=1 := by
  by_cases d : n%9=3
  · exact ⟨n/3,Or.inl (by omega),by omega⟩
  exact ⟨-(n/3),Or.inr (by omega),by omega⟩

theorem once_grid (h : 3 ∣ n) (k : ¬9 ∣ n) :
    ∃ s : ℤ, IsCoprime s n ∧ Grid n (Scaled n s) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Scaled n s a b c d ∧ Free bad a c) := by
  obtain ⟨w,e,hw⟩ := once_w h k
  let s := w^2+(w-1)^2
  have t : Degree42.Scale w s := Degree42.scale hw
  have j : IsCoprime s w := ⟨1,2-2*w,by unfold s;ring⟩
  have i : IsCoprime s 3 := by
    let u := w/3
    have m : w=1+3*u := by unfold u;omega
    exact ⟨1,-2*u-6*u^2,by unfold s;rw [m];ring⟩
  refine ⟨s,?_,scaled_grid_of e hw t⟩
  rcases e with rfl|rfl
  · exact i.mul_right j
  exact (i.mul_right j).neg_right

theorem signed_three_grid (h : n%27=3 ∨ n%27=24) :
    Grid n (Full n) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full n a b c d ∧ Free bad a c) := by
  obtain ⟨w,e,hw⟩ := once_w (n:=n) (by omega) (by omega)
  have hw' : w%9=1 := by omega
  have p : Scaled n 1=Full n := by funext a b c d; simp [Scaled]
  rw [← p]
  exact scaled_grid_of e hw (Degree42.one hw')

#print axioms scaled_grid_of
#print axioms once_grid
#print axioms signed_three_grid
end Toric

end ThreeCubesResearch.NX
