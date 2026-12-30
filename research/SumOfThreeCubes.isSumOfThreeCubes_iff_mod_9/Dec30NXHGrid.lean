import Dec30NXHBridge

/-! At every nonzero level allowed modulo nine the local cube classes at all powers of three times the level are attained by a dense family of primitive integral points. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Toric

variable {n s a b c d : ℤ}

def LocalGrid (n s : ℤ) : Prop :=
  Grid n (Scaled (3*n) s) ∧ ∀ bad : Finset ℚ,
    Grid n (fun a b c d => Scaled (3*n) s a b c d ∧ Free bad a c)

theorem local_grid_of (z : n≠0) (p : Mixed n a b c d) (q : Scaled (3*n) s a b c d) :
    LocalGrid n s := by
  have t := scaled_stable (n:=3*n) (dvd_mul_right _ _) (by omega) s
  exact ⟨grid_of p z t q,grid_free_of p z t q⟩

theorem regular_grid (z : n≠0) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (k : ¬Exceptional n) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,p,r⟩ := regular_start z h k
  rw [← scale_one]
  exact local_grid_of z p r

theorem admissible_grid (z : n≠0) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Exceptional n → s=1) ∧ LocalGrid n s := by
  by_cases k : Exceptional n
  · obtain ⟨s,i,j,a,b,c,d,p,q⟩ := exceptional_start k
    exact ⟨s,i,j,fun m => (m k).elim,local_grid_of z p q⟩
  obtain ⟨a,b,c,d,p,q⟩ := regular_start z h k
  exact ⟨1,by simp,⟨1,0,by ring⟩,fun _ => rfl,local_grid_of z p q⟩

theorem admissible_dense (z : n≠0) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Exceptional n → s=1) ∧
      ∀ bad : Finset ℚ, ∀ f : Polynomial ℚ[X], f≠0 →
        ∃ A B C D, Mixed n A B C D ∧ (Scaled (3*n) s A B C D ∧ Free bad A C) ∧ A*D<0 ∧
          testPoly f (rat D C) (rat D A)≠0 := by
  obtain ⟨s,h,i,j,g⟩ := admissible_grid z h
  exact ⟨s,h,i,j,fun bad f hf => (g.2 bad).dense f hf⟩

#print axioms regular_grid
#print axioms admissible_grid
#print axioms admissible_dense
end Toric

end ThreeCubesResearch.NX
