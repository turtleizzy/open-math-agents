import Dec26RankElim

/-! A genuine positive constant at the square rules out the second branch. -/
namespace ThreeCubesResearch.RankLine

theorem normalized_false {m r c u v k : ℚ} (hn : ∀ x : ℚ, x^3 ≠ m)
    (hk : 0 < (m-1)*k) (h : Eqn m 1 (m-1) k 1 1 r 1 m c u v) : False := by
  have hm : m ≠ 0 := fun hh => hn 0 (by simp [hh])
  have hr := normalized_first hn h
  have hn' : ∀ x : ℚ, x^3 ≠ 1/m := by
    intro x hx
    apply hn x⁻¹
    rw [inv_pow,hx,one_div,inv_inv]
  have hc : c=m := by
    have hs : Eqn (1/m) 1 (1/m-1) (-k/m^7) 1 1 (c/m^2) 1 (1/m) (r/m^2)
        (u/m^2) (v/m^3) := by
      intro t
      linear_combination (norm := (field_simp; ring)) -(h (m*t))/m^7
    have he := normalized_first hn' hs
    field_simp at he
    exact he
  subst c r
  obtain ⟨_,_,_,h3,_,_,h0⟩ := equations h
  have he : (m-1)*k= -(m*(m-1)^2)^2/4 := by
    linear_combination -(m-1)*h0 + (m-1)*(2*v-m*(m+1))/4*h3
  linarith [sq_nonneg (m*(m-1)^2)]

def Separate (α β : ℚ) : Prop := ∀ x : ℚ, β*x^3 ≠ α

set_option maxHeartbeats 1200000 in
theorem both_nonzero {α β g k a b c p q r u v : ℚ}
    (hs : Separate α β) (hβ : β ≠ 0) (hk : 0 < g*k) (ha : a ≠ 0) (hp : p ≠ 0)
    (h : Eqn α β g k a b c p q r u v) : b=0 := by
  by_contra hb
  obtain ⟨h6,h5,_⟩ := equations h
  let m := α*a^3/(β*p^3)
  let d := b/a
  have hd : d ≠ 0 := div_ne_zero hb ha
  have hn : ∀ x : ℚ, x^3 ≠ m := by
    intro x hx
    apply hs (p*x/a)
    unfold m at hx
    field_simp at hx ⊢
    linear_combination hx
  have hg : g = (m-1)*(β*p^3) := by
    unfold m
    field_simp
    linear_combination -h6
  have hq : q = p*d*m := by
    unfold m d
    field_simp
    linear_combination -h5/3
  have H : 0 < (m-1)*(k/(β*p^3*d^6)) := by
    have he : (m-1)*(k/(β*p^3*d^6))=g*k/((β*p^3)^2*d^6) := by
      rw [hg]
      field_simp
    rw [he]
    exact div_pos hk (by positivity)
  apply normalized_false (r:=c/(a*d^2)) (c:=r/(p*d^2)) (u:=u/d^2) (v:=v/d^3) hn H
  intro t
  have he := h (d*t)
  have hb' : b = d*a := (div_mul_cancel₀ b ha).symm
  rw [hb',hq,hg] at he
  have heα : α = m*(β*p^3)/a^3 := by unfold m; field_simp
  rw [heα] at he
  linear_combination (norm := (field_simp; ring)) he/(β*p^3*d^6)

end ThreeCubesResearch.RankLine
