import Dec30NXGSign

/-! At every level congruent to plus or minus one modulo nine a dense family survives the simultaneous local cube conditions and any finite list of excluded rational cube classes. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric
variable {n : ℤ}

theorem minus_one_start (h : n%9=8) :
    ∃ a b c d, Mixed n a b c d ∧ Both n 3 a b c d := by
  rw [show n=Rotation.w (n/9+1) by unfold Rotation.w;omega]
  exact Rotation.start _

theorem signed_one_start (h : n%9=1 ∨ n%9=8) :
    ∃ a b c d, Mixed n a b c d ∧ Both n 3 a b c d := by
  rcases h with i|j
  · obtain ⟨a,b,c,d,p,x,y,z⟩ := minus_one_start (n:= -n) (by omega)
    rw [← neg_neg n]
    exact ⟨_,_,_,_,p.minus,x.minus,y.minus,z.minus⟩
  exact minus_one_start j

theorem signed_one_grid (h : n%9=1 ∨ n%9=8) :
    Grid n (Both n 3) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Both n 3 a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,p,q⟩ := signed_one_start h
  have nz : n≠0 := by omega
  have cp : IsCoprime 3 n := by
    rcases h with i|j
    · exact ⟨-(n/3),1,by omega⟩
    exact ⟨n/3+1,-1,by omega⟩
  have s := both_stable nz cp 3
  exact ⟨grid_of p nz s q,grid_free_of p nz s q⟩

#print axioms signed_one_start
#print axioms signed_one_grid
end Toric

end ThreeCubesResearch.NX
