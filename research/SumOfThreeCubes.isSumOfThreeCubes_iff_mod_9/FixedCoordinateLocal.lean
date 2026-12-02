import ResidualPadic

/-! Local solubility of the binary cubic on a fixed integer coordinate,
including the entire progression z = −7 − 42t at target 114. -/
namespace ThreeCubesResearch.FixedCoordinateLocal

open ResidualPadic

private theorem cube_at_three {D : ℤ} (h : D%9=8) : ∃ y : ℤ_[3], y^3=D := by
  have h27 : D%27=8 ∨ D%27=17 ∨ D%27=26 := by omega
  rcases h27 with h8|h17|h26
  · apply PairSumFibers.three_lift D 2 (by decide)
    norm_num
    omega
  · apply PairSumFibers.three_lift D 5 (by decide)
    norm_num
    omega
  · apply PairSumFibers.three_lift D 8 (by decide)
    norm_num
    omega

private theorem smooth_two : ∀ k : ZMod 2, ∃ a b : ZMod 2,
    a^3+b^3=k ∧ (3*a^2≠0 ∨ 3*b^2≠0) := by decide
private theorem smooth_five : ∀ k : ZMod 5, ∃ a b : ZMod 5,
    a^3+b^3=k ∧ (3*a^2≠0 ∨ 3*b^2≠0) := by decide
private theorem smooth_seven : ∀ k : ZMod 7, k≠3 → k≠4 → ∃ a b : ZMod 7,
    a^3+b^3=k ∧ (3*a^2≠0 ∨ 3*b^2≠0) := by decide

theorem local_pair (D : ℤ) (h9 : D%9=7 ∨ D%9=8)
    (h7 : (D:ZMod 7)≠3 ∧ (D:ZMod 7)≠4) (p : ℕ) [Fact p.Prime] :
    ∃ x y : ℤ_[p], x^3+y^3=D := by
  by_cases p3 : p=3
  · subst p
    rcases h9 with h|h
    · obtain ⟨y,hy⟩ := cube_at_three (D:=D+1) (by omega)
      refine ⟨-1,y,?_⟩
      push_cast at hy
      linear_combination hy
    · obtain ⟨y,hy⟩ := cube_at_three h
      exact ⟨0,y,by simpa using hy⟩
  suffices ok : Smooth 1 D p by simpa using lift ok
  by_cases p2 : p=2
  · subst p; simpa [Smooth] using smooth_two D
  by_cases p5 : p=5
  · subst p; simpa [Smooth] using smooth_five D
  by_cases p7 : p=7
  · subst p; simpa [Smooth] using smooth_seven D h7.1 h7.2
  by_cases zero : (D:ZMod p)=0
  · refine ⟨1,-1,by rw [zero]; push_cast; ring,Or.inl ?_⟩
    simpa using prime_ne_zero (p:=p) (by decide : Nat.Prime 3) p3
  apply regular _ (by simp) zero
  have pp : p.Prime := Fact.out
  by_contra! small
  interval_cases p <;> contradiction

theorem choose_nine : ∀ k : ZMod 9, k≠4 → k≠5 →
    ∃ s u : ZMod 9, (s=1 ∨ s= -1) ∧ (s*k+u^3=7 ∨ s*k+u^3=8) := by decide

theorem choose_seven : ∀ k : ZMod 7, ∃ u : ZMod 7,
    k+u^3≠0 ∧ k+u^3≠3 ∧ k+u^3≠4 := by decide

theorem progression (t : ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ x y : ℤ_[p], x^3+y^3=(114+(7+42*t)^3:ℤ) := by
  apply local_pair
  · left
    have h : (114+(7+42*t)^3)%9=(7:ℤ)%9 := by
      apply Int.modEq_iff_dvd.2
      exact ⟨-50-686*t-4116*t^2-8232*t^3,by ring⟩
    exact h
  · have h : ((114+(7+42*t)^3:ℤ):ZMod 7)=2 := by
      push_cast
      rw [show (42:ZMod 7)=0 by decide,show (7:ZMod 7)=0 by decide]
      simpa using (show (114:ZMod 7)=2 by decide)
    rw [h]; decide

end ThreeCubesResearch.FixedCoordinateLocal
