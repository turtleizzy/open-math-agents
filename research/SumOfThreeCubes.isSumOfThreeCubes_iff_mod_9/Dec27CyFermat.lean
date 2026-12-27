import Dec27CyPolar

/-! The leading coefficient lies over the rational Fermat boundary. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

theorem fermat_zero {x y z : ℤ} (e : x^3+y^3+z^3=0) : x+y+z=0 := by
  have ho : Odd 3 := by decide
  by_cases hx : x=0
  · have h : y= -z := ho.pow_injective (by rw [hx] at e;linear_combination e)
    omega
  by_cases hy : y=0
  · have h : x= -z := ho.pow_injective (by rw [hy] at e;linear_combination e)
    omega
  by_cases hz : z=0
  · have h : x= -y := ho.pow_injective (by rw [hz] at e;linear_combination e)
    omega
  exact ((fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree)
    x y (-z) hx hy (neg_ne_zero.mpr hz) (by linear_combination e)).elim

theorem lead_zero {x y z s : ℤ}
    (e : s^3=3*x*y*z) (f : x+y+z=2*s) :
    x+y+z=0 ∧ (x=0 ∨ y=0 ∨ z=0) := by
  have h : (s-x)^3+(s-y)^3+(s-z)^3=0 := by
    rw [show z=2*s-x-y by omega] at e ⊢
    linear_combination e
  have k := fermat_zero h
  have hs : s=0 := by omega
  rw [hs] at e
  exact ⟨by omega,by simpa [mul_eq_zero,or_assoc] using e.symm⟩

#print axioms lead_zero

end
end ThreeCubesResearch.CycleMatrix
