import Dec26GUConeCyclic
import Mathlib.Tactic.IntervalCases

/-! Zero final trace on the particular unimodular frame. -/
namespace ThreeCubesResearch.GUCone
open Dec26GCMatrix Matrix

theorem tiny {n : ℤ} {U : Mat} (o : test n 0 U) (h : IsUnit (frame U).det) :
    |n|=0 ∨ |n|=1 ∨ |n|=2 ∨ |n|=6 ∨ |n|=7 := by
  obtain ⟨hn,ht,hq,hx,hy,hz⟩ := o
  let x := -U 2 1
  let y := U 0 1
  let z := -U 2 0
  have e : U=M x y z := orthogonal U ht hq hx hy hz
  rw [e,determinant] at hn
  rw [e,at_triple,IsUnit.mul_iff,Int.isUnit_iff,Int.isUnit_iff] at h
  obtain ⟨hp,hv⟩ := h
  have ev : x^2-x*z+z^2=1 := by
    rcases hv with hv|hv
    · exact hv
    nlinarith [sq_nonneg (x-z),sq_nonneg x,sq_nonneg z]
  have a : 3*x^2≤4 := by nlinarith [sq_nonneg (2*z-x)]
  have b : 3*z^2≤4 := by nlinarith [sq_nonneg (2*x-z)]
  have ex : -1≤x := by nlinarith
  have fx : x≤1 := by nlinarith
  have ez : -1≤z := by nlinarith
  have fz : z≤1 := by nlinarith
  rw [←hn]
  rcases hp with hp|hp
  · rw [show y=1-x by omega]
    revert ev
    interval_cases x <;> interval_cases z <;> norm_num
  rw [show y= -1-x by omega]
  revert ev
  interval_cases x <;> interval_cases z <;> norm_num

#print axioms tiny
end ThreeCubesResearch.GUCone
