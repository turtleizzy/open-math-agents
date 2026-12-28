import Dec27CRBinarySize

/-! The integral translation in the binary root construction cannot
produce a cube when the marked prime q is inert. -/
namespace ThreeCubesResearch.BinaryRoot

variable {q r y z : ℤ}

private theorem val_of_short (h : |y|≤9) : ∃ a : Fin 19, (a.val:ℤ)-9=y := by
  rw [abs_le] at h
  exact ⟨⟨(y+9).toNat,by omega⟩,by simp;omega⟩

set_option maxHeartbeats 700000 in
private theorem two_table :
    ∀ a b : Fin 19,
      let Y := (a.val:ℤ)-9
      let Z := (b.val:ℤ)-9
      let R := (Y^3+Z^3-64)/96
      ¬2∣R → R^3∣Y-basic 2 R → 32*(2+3*R) ≠ Y^3+Z^3 := by
  decide +kernel

private theorem impossible_two (hy : |y|≤9) (hz : |z|≤9) (hr : ¬2∣r)
    (h : r^3∣y-basic 2 r) (e : 32*(2+3*r)=y^3+z^3) : False := by
  obtain ⟨a,ha⟩ := val_of_short hy
  obtain ⟨b,hb⟩ := val_of_short hz
  have h' : (y^3+z^3-64)/96=r := by omega
  have t := two_table a b
  dsimp only at t
  rw [ha,hb,h'] at t
  exact t hr h e

theorem no_rem_inert (hp : Prime q) (hi : q.natAbs%3=2) (hr : ¬q∣r)
    (l w : ℤ) : rem q r l ≠ w^3 := by
  intro h
  have e := shift q r l
  rw [h,←mul_pow] at e
  obtain ⟨hq,_,hy,hz⟩ := inert_small hp hi hr e
  have hs : q=2 ∨ q= -2 := by
    rcases le_total 0 q with h|h
    · rw [abs_of_nonneg h] at hq
      exact Or.inl hq
    · rw [abs_of_nonpos h] at hq
      omega
  rcases hs with hq'|hq' <;> subst q
  · exact impossible_two hy hz hr ⟨l,by ring⟩ (by linear_combination e)
  · refine impossible_two (r:= -r) hy hz (by simpa using hr) ?_ ?_
    · exact ⟨-l,by unfold basic;ring⟩
    · linear_combination e

#print axioms no_rem_inert
end ThreeCubesResearch.BinaryRoot
