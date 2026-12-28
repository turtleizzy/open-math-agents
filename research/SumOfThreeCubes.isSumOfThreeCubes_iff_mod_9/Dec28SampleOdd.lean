import Dec28SampleParity

/-! Factor the odd interpolation determinant, including its simple zero at level zero. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix CubicBalance.SkewAlgebra

set_option maxHeartbeats 3800000 in
theorem high_det {K : Type*} [CommRing K] (x : K) :
    (high x).det=15552*x*(x-1)^2*a x^5*u x^4*v x^3*five x := by
  rw [det_succ_row_zero,Fin.sum_univ_four]
  simp only [det_fin_three,submatrix_apply]
  simp [high,Fin.succAbove]
  unfold five G₀ G₁ G₂ G₃ E₀ E₁ E₂ E₃ I₀ I₁ I₂ omega alpha a u v delta b
  ring

#print axioms high_det

end ThreeCubesResearch.SampleHeight
