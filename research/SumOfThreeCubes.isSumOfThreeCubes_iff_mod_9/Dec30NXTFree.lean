import Dec30NXTRemove
import Dec30NXFullGrid

/-! The dense families remain dense after excluding any finite list of coordinate ratios modulo rational cubes. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n a b c d : ℤ} {P : Test}

theorem grid_free_of (p : Mixed n a b c d) (hn : n≠0) (V : Stable P)
    (hp : P a b c d) (bad : Finset ℚ) :
    Grid n (fun a b c d => P a b c d ∧ Free bad a c) := by
  intro forbidden
  obtain ⟨A,B,C,D,q,h,hA,_,away⟩ := p.avoid hn V hp forbidden
  refine ⟨rat D A,away,rat_neg hA,?_⟩
  intro blocked
  let f : ℚ → ℚ := fun r => rat D A/r
  obtain ⟨i,j,k,l,r,w,hi,eq,_,g⟩ := (q.turn hA).remove hn V
    (V.turn h) (bad ∪ blocked.image f) 0
  have clear : rat l i ∉ blocked := by
    intro z
    refine g (f (rat l i)) (Finset.mem_union.mpr
      (Or.inr (Finset.mem_image_of_mem _ z))) ⟨1,?_⟩
    unfold f
    rw [←eq]
    obtain ⟨ine,_,kne⟩ := r.row.nz r.dn
    have ln := r.dn
    unfold rat
    field_simp
  exact ⟨rat l i,clear,rat_neg hi,i,j,k,l,r,⟨w,
    fun s hs => g s (Finset.mem_union.mpr (Or.inl hs))⟩,hi,eq,rfl⟩

theorem grid_free (hn : n≠0) (bad : Finset ℚ) :
    Grid n (fun a _ c _ => Free bad a c) := by
  obtain ⟨a,b,c,d,p,_⟩ := start hn
  have h := grid_free_of (P:=fun _ _ _ _ => True) p hn
    ⟨by tauto,by tauto,by intros;exact ⟨1,by decide,by tauto⟩⟩ trivial bad
  simpa using h

theorem checked_free (o : n%2=1) (h : n%9=2 ∨ n%9=7) (bad : Finset ℚ) :
    Grid n (fun a b c d => Checked n a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,p,q⟩ := checked_start o h
  have hn : n≠0 := by omega
  have cp : IsCoprime 3 n := by
    rcases h with h|h
    · exact ⟨n/3+1,-1,by omega⟩
    exact ⟨-(n/3),1,by omega⟩
  exact grid_free_of p hn (checked_stable hn cp) q bad

theorem full_free (hn : 9 ∣ n) (nz : n≠0) (bad : Finset ℚ) :
    Grid n (fun a b c d => Full n a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,p,q⟩ := full_start hn nz
  exact grid_free_of p nz (full_stable hn nz) q bad

#print axioms grid_free_of
#print axioms grid_free
#print axioms checked_free
#print axioms full_free

end Toric

end ThreeCubesResearch.NX
