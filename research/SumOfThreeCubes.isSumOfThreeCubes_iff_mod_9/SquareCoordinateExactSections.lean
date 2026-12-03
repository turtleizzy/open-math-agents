import QuadraticThirdMonomial

/-! Explicit sections of the two-cube fibration with third coordinate t². -/

namespace ThreeCubesResearch.SquareCoordinateExactSections

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem cube_section (c t : K) : c^3 + (-t^2)^3 + (t^2)^3 = c^3 := by ring

theorem negative_section {a : K} (ha : a ≠ 0) (t : K) :
    (-6*a^2+t^3/(6*a))^3+(-6*a^2-t^3/(6*a))^3+(t^2)^3 = -432*a^6 := by
  field_simp
  ring

omit [CharZero K] in
/-- A homogeneous certificate for the positive exceptional class. -/
theorem positive_identity (a t : K) :
    let n := 16*a^6
    let c := 36*a^3*(n-t^6)
    let v := t^3*(9*n-t^6)
    let d := 6*a*(t^6+3*n)
    (c+v)^3+(c-v)^3+(t^2)^3*d^3=n*d^3 := by
  dsimp
  ring

omit [CharZero K] in
private theorem dehom {x y d t n : K} (hd : d ≠ 0)
    (h : x^3+y^3+(t^2)^3*d^3=n*d^3) : (x/d)^3+(y/d)^3+(t^2)^3=n := by
  field_simp [hd]
  linear_combination h

theorem positive_section {a : K} (ha : a ≠ 0) (t : K) (hp : t^6+3*(16*a^6) ≠ 0) :
    let n := 16*a^6
    let c := 36*a^3*(n-t^6)
    let v := t^3*(9*n-t^6)
    let d := 6*a*(t^6+3*n)
    ((c+v)/d)^3+((c-v)/d)^3+(t^2)^3=n := by
  dsimp only
  apply dehom (mul_ne_zero (mul_ne_zero (by norm_num) ha) hp)
  exact positive_identity a t

omit [CharZero K] in
theorem rescaling (x y b t : K) :
    (b*x)^3+(b*y)^3+(b*t^2)^3=b^3*(x^3+y^3+(t^2)^3) := by ring

#print axioms cube_section
#print axioms negative_section
#print axioms positive_identity
#print axioms positive_section
#print axioms rescaling

end ThreeCubesResearch.SquareCoordinateExactSections
