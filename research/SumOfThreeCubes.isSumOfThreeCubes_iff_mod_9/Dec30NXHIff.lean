import Dec30NXHGrid

/-! The exact residue criterion for the common local multiplier and the dense family. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n s a b c d : ℤ}

set_option synthInstance.maxHeartbeats 600000 in
set_option synthInstance.maxSize 8192 in
set_option maxRecDepth 16000 in
theorem cube_residues : ∀ x y z : ZMod 9, x^3+y^3+z^3≠4 ∧ x^3+y^3+z^3≠5 := by
  decide +kernel

theorem Row.residues (p : Row n a b c d) (q : Full (3*n) a b c d) :
    ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  obtain ⟨⟨_,h⟩,⟨_,i⟩,_,j⟩ := q
  have u {x : ℤ} (m : Local (3*n) x) :
      ∃ y : ZMod 9, (x:ZMod 9)=y^3 := by
    obtain ⟨v,l⟩ := (m.lower (dvd_mul_right _ _ : 3 ∣ 3*n)) 2
    have e : (9:ℤ) ∣ x-v^3 := by simpa using l
    refine ⟨v,sub_eq_zero.mp ?_⟩
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ 9).mpr e
  obtain ⟨x,hx⟩ := u h
  obtain ⟨y,hy⟩ := u i
  obtain ⟨z,hz⟩ := u j
  rw [show (9:ℤ)=(9:ℕ) by rfl, ← ZMod.intCast_eq_intCast_iff _ _ 9,
    ← ZMod.intCast_eq_intCast_iff _ _ 9, ←p.level]
  push_cast
  rw [hx,hy,hz]
  exact not_or.mpr (cube_residues _ _ _)

theorem local_iff (z : n≠0) :
    (∃ s : ℤ, n ∣ s-1 ∧ IsCoprime s (3*n) ∧ (¬Exceptional n → s=1) ∧ LocalGrid n s) ↔
    ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]) := by
  refine ⟨?_,admissible_grid z⟩
  rintro ⟨s,_,_,h,g⟩
  by_cases e : Exceptional n
  · unfold Exceptional at e
    unfold Int.ModEq
    norm_num
    omega
  obtain ⟨_,_,_,m⟩ := g.1 ∅
  obtain ⟨_,_,_,a,b,c,d,p,q,_⟩ := m ∅
  rw [h e,scale_one] at q
  exact p.row.residues q

#print axioms cube_residues
#print axioms Row.residues
#print LocalGrid
#check local_iff
#print axioms local_iff
end Toric

end ThreeCubesResearch.NX
