import Dec27CRMixedBase
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-! The sections have no rational projective zero for b greater than one. -/
namespace ThreeCubesResearch.CRMixed

private theorem impossible {a d e x y z : ℚ}
    (ad : a<d) (de : d<e) (hs : y+z=1)
    (lin : a*x+d*y+e*z=0) (lev : x^3+y^3+z^3=0) : False := by
  have hx : x≠0 := by
    rintro rfl
    have u : y= -z := by
      apply (show Odd 3 by decide).pow_injective
      linear_combination lev
    linarith
  have hy : y≠0 := by
    rintro rfl
    have u : x= -z := by
      apply (show Odd 3 by decide).pow_injective
      linear_combination lev
    rw [show z=1 by linarith only [hs]] at u lin
    rw [u] at lin
    linarith
  have hz : z≠0 := by
    rintro rfl
    have u : x= -y := by
      apply (show Odd 3 by decide).pow_injective
      linear_combination lev
    rw [show y=1 by linarith only [hs]] at u lin
    rw [u] at lin
    linarith
  exact (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    x y (-z) hx hy (neg_ne_zero.mpr hz) (by linear_combination lev)

theorem no_root {b : ℤ} (h : Odd b) (hb : 1<b) (t : ℚ) :
    t^3+6*(b:ℚ)^4*t+B b≠0 := by
  intro eq
  have he : 2*(C b:ℚ)=1+(b:ℚ)^3 := by exact_mod_cast twice h
  have hv : 4*(B b:ℚ)=1-(b:ℚ)^6 := by exact_mod_cast four h
  have gt : (1:ℚ)<b := by exact_mod_cast hb
  have g : 2*(b:ℚ)<3*(b:ℚ)^3-1 := by
    have v : 0<(b:ℚ)*((b:ℚ)^2-1) := mul_pos (by linarith) (by nlinarith)
    linarith
  apply impossible (x:=t-(b:ℚ)^2) (y:=b*t+C b) (z:=1-(b*t+C b)) g
    (show 3*(b:ℚ)^3-1<3*(b:ℚ)^3+1 by linarith) (by ring)
  · linear_combination -he
  · apply mul_left_cancel₀ (show (4:ℚ)≠0 by decide)
    linear_combination 4*eq-hv+(4*b*t+2*C b+(b:ℚ)^3-1)*3*he

open Polynomial

noncomputable def cubic (b : ℤ) : ℚ[X] :=
  Polynomial.X^3+Polynomial.C (6*(b:ℚ)^4)*Polynomial.X+Polynomial.C (B b:ℚ)

theorem irreducible {b : ℤ} (h : Odd b) (hb : 1<b) : Irreducible (cubic b) := by
  have deg : (cubic b).natDegree=3 := by unfold cubic;compute_degree <;> norm_num
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [deg];decide)
  intro t he
  apply no_root h hb t
  change (cubic b).eval t=0 at he
  simpa [cubic] using he

#print axioms no_root
#print axioms irreducible
end ThreeCubesResearch.CRMixed
