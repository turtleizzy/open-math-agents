module

public import Mathlib.NumberTheory.FLT.Three
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace ThreeCubesResearch.TangentForwardLine

private theorem pair {u v x y z n : ℚ} (h : u≠0 ∨ v≠0) (hc : u^3+v^3=0)
    (hq : x*u^2+y*v^2=0) (hn : x^3+y^3+z^3=n) : ∃ k : ℚ, k^3=n := by
  have uv : v= -u := (show Odd 3 by decide).pow_injective (by linear_combination hc)
  have hu : u≠0 := by simpa [uv] using h
  have prod : (x+y)*u^2=0 := by rw [uv] at hq; linear_combination hq
  have s := (mul_eq_zero.mp prod).resolve_right (pow_ne_zero 2 hu)
  have xy : y= -x := by linarith
  exact ⟨z,by rw [xy] at hn; linear_combination hn⟩

/-- A constant-target rational affine line gives a rational cube target. -/
public theorem rational_line_forces_cube (x y z u v w n : ℚ)
    (direction : u≠0 ∨ v≠0 ∨ w≠0)
    (line : ∀ t : ℚ, (x+u*t)^3+(y+v*t)^3+(z+w*t)^3=n) : ∃ k : ℚ, k^3=n := by
  have h0 := line 0
  have h1 := line 1
  have hm := line (-1)
  have h2 := line 2
  have hc : u^3+v^3+w^3=0 := by linear_combination (h2-3*h1+3*h0-hm)/6
  have hq : x*u^2+y*v^2+z*w^2=0 := by linear_combination (h1+hm-2*h0)/6
  have hn : x^3+y^3+z^3=n := by simpa using h0
  have zero : u=0 ∨ v=0 ∨ w=0 := by
    by_contra! nz
    exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree) u v (-w)
      nz.1 nz.2.1 (neg_ne_zero.mpr nz.2.2) (by linear_combination hc)
  rcases zero with h|h|h
  · subst u
    simp at direction hc hq
    exact pair (z:=x) direction hc hq (by linear_combination hn)
  · subst v
    simp at direction hc hq
    exact pair (z:=y) direction hc hq (by linear_combination hn)
  · subst w
    simp at direction hc hq
    exact pair direction hc hq hn

end ThreeCubesResearch.TangentForwardLine
#print axioms ThreeCubesResearch.TangentForwardLine.rational_line_forces_cube
