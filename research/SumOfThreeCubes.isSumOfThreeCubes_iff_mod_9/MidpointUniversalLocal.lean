import MidpointSquarefreePencil

/-! Uniform good-prime alternatives for the fixed-level midpoint equations. -/
namespace ThreeCubesResearch.MidpointUniversalLocal
open MidpointPrimeDirections MidpointSquarefreePencil

theorem not_all_flex_families {K : Type*} [Field K] (two : (2:K)≠0)
    (a b c : K) (nz : a≠0 ∨ b≠0 ∨ c≠0) :
    ¬(a^3+b^3=0 ∧ a^3+c^3=0 ∧ b^3+c^3=0) := by
  rintro ⟨x,y,z⟩
  have A := (mul_eq_zero.mp (show 2*a^3=0 by linear_combination x+y-z)).resolve_left two
  have B := (mul_eq_zero.mp (show 2*b^3=0 by linear_combination x+z-y)).resolve_left two
  have C := (mul_eq_zero.mp (show 2*c^3=0 by linear_combination y+z-x)).resolve_left two
  rcases nz with h|h|h
  · exact pow_ne_zero 3 h A
  · exact pow_ne_zero 3 h B
  · exact pow_ne_zero 3 h C

theorem direction_on_fermat {K : Type*} [Field K] (a b c x y z : K)
    (on_curve : cubes a b c=0) (first : a*x^2+b*y^2+c*z^2≠0)
    (second : a^2*x+b^2*y+c^2*z≠0) :
    let h := -(a*x^2+b*y^2+c*z^2)/(a^2*x+b^2*y+c^2*z)
    h≠0 ∧ quad a b c ![x,y,z,h]=0 ∧ cubes (x+h*a) (y+h*b) (z+h*c)=cubes x y z := by
  intro h
  have clear : h*(a^2*x+b^2*y+c^2*z)= -(a*x^2+b*y^2+c*z^2) := by
    dsimp [h];field_simp
  refine ⟨div_ne_zero (neg_ne_zero.mpr first) second,?_,?_⟩
  · dsimp [quad];rw [on_curve]
    linear_combination 3*clear
  · dsimp [cubes] at *
    linear_combination h^3*on_curve+3*h*clear

theorem scale_squareclass {K : Type*} [Field K] (b t n f : K) (nt : n≠0) (tt : t≠0)
    (cube : n*t^3=f) : (b/t)^3=n*b^3/f := by
  rw [←cube];field_simp

#print axioms not_all_flex_families
#print axioms direction_on_fermat
#print axioms scale_squareclass
end ThreeCubesResearch.MidpointUniversalLocal
