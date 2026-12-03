import Mathlib

/-! Polynomial coordinates for the local switch and the exact first
multiplication in the example at p = 11. -/
namespace ThreeCubesResearch.ThreeFlexSwitch

theorem flex_chart {R : Type*} [CommRing R] (l u : R) :
    1+(-1+u)^3+(l*u)^3=3*u-3*u^2+(1+l^3)*u^3 := by ring

def boundary {R : Type*} [CommRing R] (a z : R) : R := 1+(a-z)^3+z^3

theorem boundary_difference {R : Type*} [CommRing R] (a z ζ : R) :
    boundary a z-boundary a ζ=(z-ζ)*(3*a*(z+ζ)-3*a^2) := by
  unfold boundary
  ring

theorem slope_factor {K : Type*} [Field K] {μ : K} (h : μ ≠ 0) :
    μ^3*boundary μ⁻¹ 0=(μ+1)*(μ^2-μ+1) := by
  simp only [boundary, sub_zero, zero_pow (by decide : 3 ≠ 0), add_zero]
  field_simp
  ring

theorem scale_depths {e t j : ℚ} (h : j=6*e+t) :
    2*j-3*e-3*(j/2)=t/2 ∧ 3*e+t/2=j/2 := by constructor <;> linarith

def shortTriple (X Y : ℚ) : ℚ × ℚ :=
  let m := 3*X^2/(2*Y)
  let U := m^2-2*X
  let V := m*(X-U)-Y
  let k := (V-Y)/(U-X)
  let X' := k^2-X-U
  (X',k*(X-X')-Y)

def firstStep : ℚ × ℚ × ℚ :=
  let P := shortTriple 462 (-756)
  let s := 84/P.1
  let w := P.2/(3*P.1)
  ((s+w)/2,(s-w)/2,21*s/2)

theorem initial_chart :
    (-2:ℤ)^3+4^3+21^3=7*11^3 ∧
    12*(7:ℚ)/(2/11)=462 ∧ 36*(7:ℚ)*(-6/11)/(2/11)= -756 := by norm_num

theorem first_step_units :
    let (x,y,z) := firstStep
    (x/(y+z)+1)/1331 = (127217431361125:ℚ)/228913243979437639 ∧
    1/(11*x) = (-7476689279268745:ℚ)/59586842837780264 := by
  norm_num [firstStep,shortTriple]

theorem choice_of_multiplier :
    (127217431361125:ZMod 11)=6 ∧ (228913243979437639:ZMod 11)=6 ∧
    (-7476689279268745:ZMod 11)=3 ∧ (59586842837780264:ZMod 11)=6 ∧
    (847:ℕ)=11^2*7 ∧ 847 % 3=1 ∧
    (3:ZMod 11)=6*6 ∧ (-1:ZMod 11)=7*6*6 ∧ (6:ZMod 11)^3=7 := by decide

#print axioms flex_chart
#print axioms boundary_difference
#print axioms slope_factor
#print axioms scale_depths
#print axioms initial_chart
#print axioms first_step_units
#print axioms choice_of_multiplier
end ThreeCubesResearch.ThreeFlexSwitch
