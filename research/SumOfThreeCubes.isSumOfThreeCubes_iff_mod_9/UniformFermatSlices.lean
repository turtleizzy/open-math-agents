import FixedCoordinateLocal

/-! A simultaneous progression of everywhere locally soluble Fermat slices for every admissible target. -/

namespace ThreeCubesResearch.UniformFermatSlices

private def seed (n : ℤ) (u : ZMod 9) (v : ZMod 7) : ℤ :=
  63*(n+1) + 28*u.val + 36*v.val

private theorem seed_two (n k : ℤ) (u : ZMod 9) (v : ZMod 7) :
    ((seed n u v+126*k:ℤ):ZMod 2) = (n:ZMod 2)+1 := by
  push_cast [seed]
  rw [show (63:ZMod 2)=1 by decide, show (28:ZMod 2)=0 by decide,
      show (36:ZMod 2)=0 by decide, show (126:ZMod 2)=0 by decide]
  ring

private theorem seed_nine (n k : ℤ) (u : ZMod 9) (v : ZMod 7) :
    ((seed n u v+126*k:ℤ):ZMod 9) = u := by
  push_cast [seed]
  rw [show (63:ZMod 9)=0 by decide, show (28:ZMod 9)=1 by decide,
      show (36:ZMod 9)=0 by decide, show (126:ZMod 9)=0 by decide]
  simp

private theorem seed_seven (n k : ℤ) (u : ZMod 9) (v : ZMod 7) :
    ((seed n u v+126*k:ℤ):ZMod 7) = v := by
  push_cast [seed]
  rw [show (63:ZMod 7)=0 by decide, show (28:ZMod 7)=0 by decide,
      show (36:ZMod 7)=1 by decide, show (126:ZMod 7)=0 by decide]
  simp

/-- The sign and progression are chosen once for an entire integer target.
The signed residual is a positive cubic in k for all sufficiently large k.
Every member has a simultaneous integral local pair at every finite place. -/
theorem all_targets (n : ℤ) (h4 : (n:ZMod 9)≠4) (h5 : (n:ZMod 9)≠5) :
    ∃ s r : ℤ, (s=1 ∨ s= -1) ∧ ∀ k : ℤ,
      let t := r + 126*k
      let M := s*n+t^3
      let z := -s*t
      M=s*(n-z^3) ∧ (M:ZMod 2)=1 ∧ (M%9=7 ∨ M%9=8) ∧
      (M:ZMod 7)≠0 ∧ (M:ZMod 7)≠3 ∧ (M:ZMod 7)≠4 ∧
      ∀ (p : ℕ) [Fact p.Prime], ∃ x y : ℤ_[p], x^3+y^3=(n-z^3:ℤ) := by
  obtain ⟨s₉,u,hs,hu⟩ := FixedCoordinateLocal.choose_nine n h4 h5
  obtain ⟨s,hs,hs₉⟩ : ∃ s : ℤ, (s=1 ∨ s= -1) ∧ (s:ZMod 9)=s₉ := by
    rcases hs with h|h
    · exact ⟨1,Or.inl rfl,by simp [h]⟩
    · exact ⟨-1,Or.inr rfl,by simp [h]⟩
  obtain ⟨v,hv₀,hv₃,hv₄⟩ := FixedCoordinateLocal.choose_seven ((s*n:ℤ):ZMod 7)
  refine ⟨s,seed n u v,hs,?_⟩
  intro k
  let t := seed n u v + 126*k
  let M := s*n+t^3
  let z := -s*t
  change M=s*(n-z^3) ∧ _
  have heq : M=s*(n-z^3) := by rcases hs with rfl|rfl <;> dsimp [M,z] <;> ring
  have htwo : (M:ZMod 2)=1 := by
    have hs₂ : (s:ZMod 2)=1 := by rcases hs with rfl|rfl <;> decide
    have e : ∀ a : ZMod 2, a+(a+1)^3=1 := by decide
    dsimp [M]; push_cast; rw [hs₂,one_mul,show (t:ZMod 2)=(n:ZMod 2)+1 from seed_two ..]
    exact e _
  have hnine : M%9=7 ∨ M%9=8 := by
    have hM : (M:ZMod 9)=s₉*(n:ZMod 9)+u^3 := by
      dsimp [M]; push_cast; rw [hs₉,show (t:ZMod 9)=u from seed_nine ..]
    have hseven : (M:ZMod 9)=7 → M%9=7 := fun h =>
      (ZMod.intCast_eq_intCast_iff M 7 9).mp (by simpa using h)
    have height : (M:ZMod 9)=8 → M%9=8 := fun h =>
      (ZMod.intCast_eq_intCast_iff M 8 9).mp (by simpa using h)
    exact hu.imp (fun h => hseven (hM.trans h)) (fun h => height (hM.trans h))
  have hseven : (M:ZMod 7)=((s*n:ℤ):ZMod 7)+v^3 := by
    dsimp [M]; push_cast; rw [show (t:ZMod 7)=v from seed_seven ..]
  have se₀ : (M:ZMod 7)≠0 := hseven ▸ hv₀
  have se₃ : (M:ZMod 7)≠3 := hseven ▸ hv₃
  have se₄ : (M:ZMod 7)≠4 := hseven ▸ hv₄
  refine ⟨heq,htwo,hnine,se₀,se₃,se₄,?_⟩
  intro p hp
  obtain ⟨x,y,hxy⟩ := FixedCoordinateLocal.local_pair M hnine ⟨se₃,se₄⟩ p
  change ∃ x y : ℤ_[p], x^3+y^3=(n-z^3:ℤ)
  rw [heq] at hxy
  rcases hs with h|h
  · exact ⟨x,y,by simpa only [h,one_mul] using hxy⟩
  · refine ⟨-x,-y,?_⟩
    rw [h] at hxy
    push_cast at hxy ⊢
    linear_combination -hxy

#print axioms all_targets

end ThreeCubesResearch.UniformFermatSlices
