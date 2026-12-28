import Dec27GEFlexWild

/-! A rational flex norm plane containing an integral point of level ±3 modulo
nine cannot have nonzero square discriminant. -/

namespace ThreeCubesResearch.GEFlex

variable {a b f g x y z : ℤ}

private theorem classes (x : ℤ) :
    (3∣x ∧ 9∣x^3) ∨ (3∣x-1 ∧ 9∣x^3-1) ∨ (3∣x+1 ∧ 9∣x^3+1) := by
  rcases (show 3∣x ∨ 3∣x-1 ∨ 3∣x+1 by omega) with h|h|h
  · obtain ⟨u,rfl⟩ := h
    exact Or.inl ⟨⟨u,rfl⟩,⟨3*u^3,by ring⟩⟩
  · obtain ⟨u,hu⟩ := h
    right; left
    exact ⟨⟨u,hu⟩,u+3*u^2+3*u^3,by rw [show x=1+3*u by omega]; ring⟩
  · obtain ⟨u,hu⟩ := h
    right; right
    exact ⟨⟨u,hu⟩,u-3*u^2+3*u^3,by rw [show x= -1+3*u by omega]; ring⟩

private theorem same (ht : (x^3+y^3+z^3)%9=3 ∨ (x^3+y^3+z^3)%9=6) :
    ¬3∣y ∧ 3∣x-y ∧ 3∣z-y := by
  rcases classes x with h|h|h <;> rcases classes y with k|k|k <;>
    rcases classes z with l|l|l <;> omega

theorem obstruction {q : ℤ} (h : ¬ (3∣a ∧ 3∣b)) (hfg : ¬ (3∣f ∧ 3∣g))
    (ht : (x^3+y^3+z^3)%9=3 ∨ (x^3+y^3+z^3)%9=6)
    (row : A a b f g*x+B a b f g*y+C a b f g*z=0)
    (sq : Disc (A a b f g) (B a b f g) (C a b f g)=q^2) : q=0 := by
  rw [discriminant] at sq
  have dv : Scale a b f g ^ 2 ∣ q^2 := ⟨Base a b f g,sq.symm⟩
  obtain ⟨u,hu⟩ := (Int.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  by_cases e : Scale a b f g = 0
  · rw [hu,e,zero_mul]
  rw [hu,mul_pow] at sq
  have bs : Base a b f g=u^2 := mul_left_cancel₀ (pow_ne_zero 2 e) sq
  obtain ⟨hy,hx,hz⟩ := same ht
  exact False.elim (no_base h hfg hy hx hz row bs.symm)

#print axioms obstruction

end ThreeCubesResearch.GEFlex
