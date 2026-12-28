import Dec27IDPencilPositive

/-! Every putative rational point has a predecessor for its doubled abscissa. -/
namespace ThreeCubesResearch.ID.Pencil

theorem abscissa {x y : ℚ} (h : Curve x y) :
    D y=(x^2+72)^2/(4*x*(x-6)*(x+12)) := by
  obtain ⟨hx,hy,he⟩ := h
  have hf : x*y^2=(x-6)*(x+12) := by linear_combination he
  unfold D
  rw [mul_assoc (4*x),←hf]
  field_simp
  linear_combination (x*y^2+x^2-6*x-72)*he

theorem half {u y : ℚ} (h : Curve (u^2) y) :
    ∃ z w : ℚ, Curve z w ∧ D w=u^2 := by
  obtain ⟨hu,hy,he⟩ := h
  let U := 2*u^2+6+2*u*y
  have hU : U*(2*u)^2=U^2-12*U+324 := by
    unfold U
    linear_combination -4*he
  have hp : 0<U := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (2*u)),sq_nonneg (U-6)]
  obtain ⟨w,hw⟩ := otherSquare hp hU
  have hw0 : w≠0 := by intro h;rw [hw,h] at hp;norm_num at hp
  let z := (U-6+2*u*w)/2
  have hz : z*w^2=z^2+6*z-72 := by
    rw [←hw]
    unfold z
    rw [hw] at hU ⊢
    linear_combination -hU/4
  have hz0 : z≠0 := by intro h;rw [h] at hz;norm_num at hz
  refine ⟨z,w,⟨hz0,hw0,hz⟩,?_⟩
  unfold D
  rw [hw] at hU
  field_simp
  linear_combination -hU

theorem backward {x y : ℚ} (h : Curve x y) :
    ∃ z w v : ℚ, Curve z w ∧ Curve (D w) v ∧ D v=D y := by
  obtain ⟨u,v,hu,hv⟩ := chooseSquare h
  obtain ⟨z,w,hz,hw⟩ := half hu
  exact ⟨z,w,v,hz,by rwa [hw],hv⟩

#print axioms abscissa
#print axioms backward
end ThreeCubesResearch.ID.Pencil
