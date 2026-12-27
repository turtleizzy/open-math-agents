import Dec27TraceBase

/-! A point on the 3-isogenous twist over the base function field. -/
namespace ThreeCubesResearch.CoordTrace

section
variable {K : Type*} [Field K] [CharZero K] {D x y : K}

theorem to_pair (hx : x≠0) (hy : y^2=x^3-432*D^2) :
    D=((36*D+y)/(6*x))^3+((36*D-y)/(6*x))^3 := by
  field_simp
  linear_combination -216*D*hy

omit [CharZero K] in
theorem to_twist (hx : x≠0) (hy : y^2=x^3+16*D^2) :
    (y*(x^3-128*D^2)/x^3)^2=((x^3+64*D^2)/x^2)^3-432*D^2 := by
  field_simp
  linear_combination (x^3-128*D^2)^2*hy

theorem point_pair (hx : x≠0) (hy : y^2=x^3+16*D^2) :
    ∃ u v : K, D=u^3+v^3 := by
  by_cases h : x^3+64*D^2=0
  · refine ⟨-4*D/x,0,?_⟩
    field_simp
    linear_combination D*h
  · exact ⟨_,_,to_pair (div_ne_zero h (pow_ne_zero 2 hx)) (to_twist hx hy)⟩

end

theorem only_torsion {n : ℤ} (hn : 3 ∣ n) (h9 : ¬9 ∣ n) {x y : RatFunc ℚ}
    (hy : y^2=x^3+16*(baseD n)^2) :
    x=0 ∧ (y=4*baseD n ∨ y= -(4*baseD n)) := by
  have h : x=0 := by
    by_contra hx
    exact no_linear_pair hn h9 (point_pair hx hy)
  refine ⟨h,eq_or_eq_neg_of_sq_eq_sq _ _ ?_⟩
  rw [hy,h]
  ring

#print axioms only_torsion
end ThreeCubesResearch.CoordTrace
