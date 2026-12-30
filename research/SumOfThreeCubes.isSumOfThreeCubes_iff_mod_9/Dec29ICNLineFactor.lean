import Dec29ICNLine

/-! Diagonalization over the Eisenstein field and the two grids of lines. -/

namespace ThreeCubesResearch.ICN.Line

variable {R : Type*} [CommRing R]

theorem diagonal {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (a b : R) :
    let j := 1 + 2 * ω
    let x := a - ω*b
    let y := -a - (1+ω)*b
    j ^ 2 = -3 ∧ x*y = -quad a b ∧ x ^ 3 + y ^ 3 = j ^ 3 * (a*b*(a+b)) := by
  dsimp only
  have hj : (1+2*ω)^2 = -3 := by linear_combination 4*hω
  have hm : (a-ω*b)*(-a-(1+ω)*b) = -quad a b := by
    unfold quad
    linear_combination b^2*hω
  refine ⟨hj,hm,?_⟩
  have hs : (a-ω*b) + (-a-(1+ω)*b) = -(1+2*ω)*b := by ring
  have he (u v : R) : u^3 + v^3 = (u+v)^3 - 3*(u*v)*(u+v) := by ring
  rw [he,hs,hm]
  unfold quad
  linear_combination -(1+2*ω)*b*(a^2+a*b+b^2)*hj

theorem line_product {j x y q N c : R} (hj : j ^ 2 = -3)
    (hxy : x*y = -q) (he : x ^ 3 + y ^ 3 = j ^ 3 * (N+c^3)) :
    cut q N c = -(x ^ 3 - j ^ 3 * c ^ 3) * (y ^ 3 - j ^ 3 * c ^ 3) := by
  have h6 : j^6 = -27 := by rw [show j^6 = (j^2)^3 by ring,hj]; ring
  have hxy3 : x^3*y^3 = -q^3 := by rw [←mul_pow,hxy]; ring
  unfold cut
  linear_combination hxy3 - j^3*c^3*he - c^3*N*h6

theorem factor {a b c N ω : R} (hω : ω ^ 2 + ω + 1 = 0)
    (hs : a * b * (a+b) = N + c ^ 3) :
    let j := 1 + 2 * ω
    let x := a - ω*b
    let y := -a - (1+ω)*b
    cut (quad a b) N c = -(x ^ 3 - j ^ 3 * c ^ 3) * (y ^ 3 - j ^ 3 * c ^ 3) := by
  obtain ⟨hj,hxy,h3⟩ := diagonal hω a b
  rw [hs] at h3
  exact line_product hj hxy h3

#print axioms diagonal
#print axioms factor

end ThreeCubesResearch.ICN.Line
