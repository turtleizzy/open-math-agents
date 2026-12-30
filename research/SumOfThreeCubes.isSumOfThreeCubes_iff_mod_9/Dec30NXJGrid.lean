import Dec30NXJSign

/-! The scaled local criterion now needs a multiplier only in the classes plus or minus twelve modulo twenty-seven. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n : ℤ}

def Twelve (n : ℤ) : Prop := n%27=12 ∨ n%27=15

theorem signed_seven_start (k : n%27=6 ∨ n%27=21) :
    ∃ a b c d, Mixed n a b c d ∧ Scaled (3*n) 1 a b c d := by
  obtain ⟨w,e,hw⟩ := once_w (n:=n) (by omega) (by omega)
  obtain ⟨a,b,c,d,p,q⟩ := Seven.start (w:=w) (by omega)
  rw [← scale_one] at q
  have s := q.tripled (dvd_mul_right _ _)
  rcases e with rfl|rfl
  · exact ⟨_,_,_,_,p,s⟩
  have z := s.minus
  rw [mul_neg]
  exact ⟨_,_,_,_,p.minus,z⟩

theorem individual_start (z : n≠0) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (k : ¬Twelve n) :
    ∃ a b c d, Mixed n a b c d ∧ Scaled (3*n) 1 a b c d := by
  by_cases m : Exceptional n
  · exact signed_seven_start (by unfold Exceptional at m;unfold Twelve at k;omega)
  exact regular_start z h m

theorem individual_grid (z : n≠0) (h : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (k : ¬Twelve n) :
    Grid n (Full (3*n)) ∧ ∀ bad : Finset ℚ,
      Grid n (fun a b c d => Full (3*n) a b c d ∧ Free bad a c) := by
  obtain ⟨a,b,c,d,p,r⟩ := individual_start z h k
  rw [← scale_one]
  exact local_grid_of z p r

theorem sharper_local_iff (z : n≠0) :
    (∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Twelve n → s=1) ∧ LocalGrid n s) ↔
    ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  constructor
  · rintro ⟨s,i,j,h,g⟩
    exact (local_iff z).mp ⟨s,i,j,fun k => h (by unfold Exceptional at k;unfold Twelve;omega),g⟩
  intro h
  by_cases k : Twelve n
  · obtain ⟨s,i,j,_,g⟩ := (local_iff z).mpr h
    exact ⟨s,i,j,fun r => (r k).elim,g⟩
  obtain ⟨a,b,c,d,p,q⟩ := individual_start z h k
  exact ⟨1,by simp,⟨1,0,by ring⟩,fun _ => rfl,local_grid_of z p q⟩

#print Twelve
#check individual_grid
#print axioms individual_grid
#print axioms sharper_local_iff
end Toric

end ThreeCubesResearch.NX
