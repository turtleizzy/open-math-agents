import Dec28EBRamTangent

/-! At levels of exact 3-adic valuation one, same-scalar secants cycle among 27, 3 and 9. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n a b : ℤ} {P Q : Point ℤ}

theorem scale_chord (n a b : ℤ) (P Q : Point ℤ) :
    chord n (scale a P) (scale b Q)=scale ((a*b)^2) (chord n P Q) := by
  funext i
  simp only [chord,mix,scale]
  ring

theorem AtScale.secant (h : AtScale n a P) (j : AtScale n b Q)
    (u : a≠0) (v : b≠0) (x : S P≠0) (y : S Q≠0) :
    AtScale n (3*(a*b)^2) (chord n P Q) := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨U,V,j⟩ := j
  have t := FixedGrid.secant h j (by rw [S_scale]; exact mul_ne_zero u x)
    (by rw [S_scale]; exact mul_ne_zero v y)
  rw [scale_chord,scale_mul] at t
  exact ⟨_,_,t⟩

theorem AtScale.secant27 (r : Ramified n) (h : AtScale n 27 P) (j : AtScale n 27 Q)
    (x : S P≠0) (y : S Q≠0) :
    AtScale n 3 (chord n P Q) := by
  apply (AtScale.stable r (show (3:ℤ)∣3 by decide) 4).mp
  rw [show (27:ℤ)^4*3=3*(27*27)^2 by decide]
  exact h.secant j (by decide) (by decide) x y

theorem AtScale.secant3 (r : Ramified n) (h : AtScale n 3 P) (j : AtScale n 3 Q)
    (x : S P≠0) (y : S Q≠0) :
    AtScale n 9 (chord n P Q) := by
  apply (AtScale.stable r (show (3:ℤ)∣9 by decide) 1).mp
  rw [show (27:ℤ)^1*9=3*(3*3)^2 by decide]
  exact h.secant j (by decide) (by decide) x y

theorem AtScale.secant9 (r : Ramified n) (h : AtScale n 9 P) (j : AtScale n 9 Q)
    (x : S P≠0) (y : S Q≠0) :
    AtScale n 27 (chord n P Q) := by
  apply (AtScale.stable r (show (3:ℤ)∣27 by decide) 2).mp
  rw [show (27:ℤ)^2*27=3*(9*9)^2 by decide]
  exact h.secant j (by decide) (by decide) x y

#print axioms AtScale.secant27
#print axioms AtScale.secant3
#print axioms AtScale.secant9

end ThreeCubesResearch.FixedGrid
