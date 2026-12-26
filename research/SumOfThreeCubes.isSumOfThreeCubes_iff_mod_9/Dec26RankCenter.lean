import Dec26RankBoth

/-! The exceptional case where one of the quadratics is linear. -/
namespace ThreeCubesResearch.RankLine

theorem Separate.left {α β : ℚ} (h : Separate α β) : α ≠ 0 := by
  intro H
  exact h 0 (by simp [H])

theorem Separate.swap {α β : ℚ} (h : Separate α β) (hb : β ≠ 0) : Separate β α := by
  intro x hx
  have h0 : x ≠ 0 := fun he => hb (by simp [← hx,he])
  exact h x⁻¹ (by rw [inv_pow,← hx]; field_simp)

theorem single {α β g k b c p q r u v : ℚ}
    (hs : Separate α β) (hβ : β ≠ 0) (hk : 0 < g*k)
    (h : Eqn α β g k 0 b c p q r u v) : b=0 := by
  by_contra hb
  have hg : g ≠ 0 := fun e => by simp [e] at hk
  obtain ⟨h6,h5,h4,h3,h2,h1,h0⟩ := equations h
  have hp : p ≠ 0 := fun e => hg (by simp [e] at h6; exact h6)
  have hq : q=0 := by
    apply mul_left_cancel₀ (mul_ne_zero hβ (pow_ne_zero 2 hp))
    linear_combination -h5/3
  subst q
  have hu : b^2*u=3*c^2 := by
    apply mul_left_cancel₀ (mul_ne_zero hs.left hb)
    linear_combination u*h3-h1
  have hr : r=2*p*u/3 := by
    apply mul_left_cancel₀ (mul_ne_zero hβ (pow_ne_zero 2 hp))
    linear_combination (2*u*h6-h4)/3
  have h2' : 9*α*b^2*c=β*p^3*u^2 := by
    rw [hr] at h2
    linear_combination 3*h2-3*u^2*h6
  have hc : c ≠ 0 := by
    intro e
    subst c
    have eu : u=0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hb)
      linear_combination hu
    subst u
    have he : g*k=-(g*v)^2 := by
      rw [hr] at h0
      linear_combination -g*h0
    linarith [sq_nonneg (g*v)]
  apply hs (p*c/b^2)
  field_simp
  apply mul_left_cancel₀ hc
  linear_combination (-β*p^3*(b^2*u+3*c^2)*hu - b^4*h2')/9

theorem vanish_left {α β g k a b c p q r u v : ℚ}
    (hs : Separate α β) (hβ : β ≠ 0) (hk : 0 < g*k)
    (h : Eqn α β g k a b c p q r u v) : b=0 := by
  by_cases ha : a=0
  · subst a
    exact single hs hβ hk h
  by_cases hp : p=0
  · have he := (equations h).2.1
    rw [hp] at he
    apply mul_left_cancel₀ (mul_ne_zero hs.left (pow_ne_zero 2 ha))
    linear_combination he/3
  exact both_nonzero hs hβ hk ha hp h

theorem centered {α β g k a b c p q r u v : ℚ}
    (hs : Separate α β) (hβ : β ≠ 0) (hk : 0 < g*k)
    (h : Eqn α β g k a b c p q r u v) : b=0 ∧ q=0 ∧ v=0 ∧ α*c^3-β*r^3=k := by
  have hb := vanish_left hs hβ hk h
  have hq := vanish_left (hs.swap hβ) hs.left (by simpa using hk : 0 < (-g)*(-k)) h.swap
  subst b q
  obtain ⟨_,_,_,h3,_,_,h0⟩ := equations h
  have hg : g ≠ 0 := fun e => by simp [e] at hk
  have hv : v=0 := by
    apply mul_left_cancel₀ hg
    linear_combination -h3/2
  subst v
  exact ⟨rfl,rfl,rfl,by linear_combination h0⟩

end ThreeCubesResearch.RankLine
