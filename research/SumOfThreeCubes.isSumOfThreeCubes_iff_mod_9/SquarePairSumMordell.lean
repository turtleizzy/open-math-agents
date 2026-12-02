import QuarticSubfieldDescent

namespace ThreeCubesResearch.SquarePairSumMordell

theorem model {K : Type*} [Field K] [CharZero K] (σ T x y z n : K)
    (nσ : σ≠0) (pair : x+y=σ*T^2) (on : x^3+y^3+z^3=n) :
    (36*T*(x-y)/σ)^2=(-12*z/σ)^3-432*T^6+1728*n/σ^3 := by
  field_simp [nσ]
  rw [←on]
  have h : (σ*T^2)^3+3*(σ*T^2)*(x-y)^2=4*(x^3+y^3) := by
    rw [←pair];ring
  linear_combination 432*h

theorem first_coefficient : ¬∃ a : ℚ, a^3= -432 := by
  rintro ⟨a,ha⟩
  exact QuarticSubfieldDescent.no_rat_cube (-a) (by linear_combination -ha)

theorem cube_classes (σ n : ℚ) (hn : ¬∃ x : ℚ,x^3=n) (nonz : σ≠0) :
    (¬∃ b : ℚ,b^3=1728*n/σ^3) ∧
    (¬∃ b : ℚ,b^3=4*(-432)*(1728*n/σ^3)) := by
  constructor
  · rintro ⟨b,h⟩
    apply hn
    refine ⟨b*σ/12,?_⟩
    field_simp [nonz] at h
    linear_combination h/1728
  · rintro ⟨b,h⟩
    apply hn
    refine ⟨-b*σ/144,?_⟩
    field_simp [nonz] at h
    linear_combination -h/2985984

#print axioms model
#print axioms first_coefficient
#print axioms cube_classes
end ThreeCubesResearch.SquarePairSumMordell
