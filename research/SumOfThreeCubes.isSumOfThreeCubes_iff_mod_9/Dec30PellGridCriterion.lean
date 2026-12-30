import Dec30PellGridUniversal

/-! The simultaneous prime prescription criterion is exactly equivalent to admissibility at nonzero levels. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

theorem flexible_iff (nz : n≠0) (h : Stable P) :
    Flexible n P ↔ ∃ a b c d, Mixed n a b c d ∧ P a b c d := by
  constructor
  · rintro ⟨T,_,_,g⟩
    have f := g ∅ (by simp) (fun _ => 1) (by simp) ∅
    obtain ⟨_,_,_,i⟩ := f ∅
    obtain ⟨_,_,_,a,b,c,d,u,v,_⟩ := i ∅
    exact ⟨a,b,c,d,u,v.1⟩
  rintro ⟨a,b,c,d,p,q⟩
  obtain ⟨s⟩ := prepare nz h p q
  exact s.flexible h

def TestLevel (n : ℤ) :=
  ∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Twelve n → s=1) ∧
    Flexible n (Scaled (3*n) s)

theorem criterion (nz : n≠0) :
    TestLevel n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  refine ⟨?_,universal nz⟩
  rintro ⟨s,i,j,u,g⟩
  have h := scaled_stable (n:=3*n) (dvd_mul_right _ _) (by omega) s
  obtain ⟨a,b,c,d,p,q⟩ := (flexible_iff nz h).mp g
  exact (sharper_local_iff nz).mp ⟨s,i,j,u,local_grid_of nz p q⟩

#print TestLevel
#print Flexible
#print axioms flexible_iff
#print axioms criterion

end ThreeCubesResearch.PellGrid
