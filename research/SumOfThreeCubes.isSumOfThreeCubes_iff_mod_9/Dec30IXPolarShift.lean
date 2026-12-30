import Dec30IXPolarScale

/-! From shifted coefficient estimates to the four content inequalities at the initial modulus. -/
namespace ThreeCubesResearch.IX.Polar

variable {d z e x y f g : ℝ}

noncomputable def up (d z x f : ℝ) : ℝ :=
  (d-2)*ξ-x+max 0 (z+ξ+x-f)

noncomputable def down (d z y g : ℝ) : ℝ :=
  (d-1-2*L)*ξ-y+max 0 (z+y-g)

theorem fromBounds (hup : up d z x f ≤ z+e) (hdown : down d z y g ≤ z+e) :
    Shift d z e x y f g := by
  unfold up at hup
  unfold down at hdown
  refine ⟨?_,?_,?_,?_⟩
  · linarith [le_max_left 0 (z+ξ+x-f)]
  · linarith [le_max_left 0 (z+y-g)]
  · linarith [le_max_right 0 (z+ξ+x-f)]
  · linarith [le_max_right 0 (z+y-g)]

theorem price (u v : ℝ) (h : (1-z+u)*a ≤ v) (hv : v ≤ τ-z-e) :
    u ≤ U-c*z-e/a := by
  unfold a τ U c at *
  linarith

/-- In degree two there is information on two individual residual
values and on the denominator at the downward direction. -/
theorem two (h : Shift 2 z e x y f g) :
    ξ-e ≤ f ∧ gain-e ≤ g ∧ gain-z-e ≤ y := by
  obtain ⟨_,hy,hf,hg⟩ := h
  unfold ξ gain L at *
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms fromBounds
#print axioms price
#print axioms two

end ThreeCubesResearch.IX.Polar
