import Dec28EBDegree

namespace ThreeCubesResearch.QuadraticContact

theorem weights {u₀ u₁ u₂ u₃ u₄ u₅ u₆ : ℚ}
    (h : ∀ t : ℚ, u₀+u₁*t+u₂*t^2+u₃*t^3+u₄*t^4+u₅*t^5+u₆*t^6=0) :
    u₀=0 ∧ u₁=0 ∧ u₂=0 ∧ u₃=0 ∧ u₄=0 ∧ u₅=0 ∧ u₆=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination h 0
  · linear_combination 3*h 1/4 - 3*h (-1)/4 - 3*h 2/20 + 3*h (-2)/20 + h 3/60 - h (-3)/60
  · linear_combination - 49*h 0/36 + 3*h 1/4 + 3*h (-1)/4 - 3*h 2/40 - 3*h (-2)/40 + h 3/180 + h (-3)/180
  · linear_combination - 13*h 1/48 + 13*h (-1)/48 + h 2/6 - h (-2)/6 - h 3/48 + h (-3)/48
  · linear_combination 7*h 0/18 - 13*h 1/48 - 13*h (-1)/48 + h 2/12 + h (-2)/12 - h 3/144 - h (-3)/144
  · linear_combination h 1/48 - h (-1)/48 - h 2/60 + h (-2)/60 + h 3/240 - h (-3)/240
  linear_combination - h 0/36 + h 1/48 + h (-1)/48 - h 2/120 - h (-2)/120 + h 3/720 + h (-3)/720

#print axioms weights

end ThreeCubesResearch.QuadraticContact
