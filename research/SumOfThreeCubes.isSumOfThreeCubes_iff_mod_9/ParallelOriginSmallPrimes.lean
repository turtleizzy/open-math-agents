import CubicPath

/-! Boundary-line tests at the small primes for a plane through an arbitrary
primitive affine source. -/
namespace ThreeCubesResearch.ParallelOriginSmallPrimes

theorem dyadic_point (x y z : ZMod 2) (curve : x^3+y^3+z^3=0)
    (primitive : ¬(x=0 ∧ y=0 ∧ z=0)) :
    (x=0 ∧ y=1 ∧ z=1) ∨ (x=1 ∧ y=0 ∧ z=1) ∨ (x=1 ∧ y=1 ∧ z=0) := by
  revert x y z
  decide +kernel

theorem dyadic_quadratic (x y : ZMod 2) :
    x^2+x*y+y^2=0 ↔ x=0 ∧ y=0 := by
  revert x y
  decide +kernel

def count (p : ℕ) [NeZero p] : ℕ :=
  (∑ x : ZMod p, ∑ y : ZMod p, if x^3+y^3+1=0 then 1 else 0) +
    (∑ y : ZMod p, if y^3+1=0 then 1 else 0)

theorem small_counts : count 5=6 ∧ count 7=9 := by
  decide +kernel

theorem mod_nine_zero (x y z : ZMod 9) (curve : x^3+y^3+z^3=0) :
    (3*x=0 ∨ 3*y=0 ∨ 3*z=0) ∧
      ((3*x=0 ∧ 3*y=0) → 3*z=0) ∧
      ((3*x=0 ∧ 3*z=0) → 3*y=0) ∧ ((3*y=0 ∧ 3*z=0) → 3*x=0) := by
  revert x y z
  decide +kernel

theorem ramified_roots (x : ZMod 27) (h : x^3+1=0) : x=8 ∨ x=17 ∨ x=26 := by
  revert x
  decide +kernel

theorem ramified_nonsplit (a b c : ZMod 27) :
    ¬ (∀ x : ZMod 27, (x-a)*(x-b)*(x-c)=x^3+1) := by
  intro h
  have ha : a^3+1=0 := by simpa using (h a).symm
  have hb : b^3+1=0 := by simpa using (h b).symm
  have hc : c^3+1=0 := by simpa using (h c).symm
  have sum : 2*(a+b+c)=0 := by
    linear_combination -(h 1) - (h (-1)) + 2*(h 0)
  obtain ha|ha|ha := ramified_roots _ ha
  all_goals obtain hb|hb|hb := ramified_roots _ hb
  all_goals obtain hc|hc|hc := ramified_roots _ hc
  all_goals subst a; subst b; subst c; revert sum; decide +kernel

theorem reduced_cubic (x y z d n : ZMod 27) :
    x^3+y^3+(3*z)^3-n*(3*d)^3=x^3+y^3 := by
  have : (3:ZMod 27)^3=0 := by decide +kernel
  simp [mul_pow,this]

theorem denominator_obstruction_example :
    (31:ℤ)^3+(-30)^3+5^3=4*9^3 ∧
    ∀ x y z d : ZMod 9, x^3+y^3+z^3=4*d^3 → 3*d=0 := by
  constructor
  · norm_num
  · decide +kernel

theorem additive_boundary {R : Type*} [CommRing R] (x y m n d : R) :
    x^3+y^3+(-x-y+3*m)^3-n*(3*d)^3 =
    -3*x*y*(x+y)+9*((x+y)^2*m-3*(x+y)*m^2+3*m^3-3*n*d^3) := by ring

#print axioms dyadic_point
#print axioms dyadic_quadratic
#print axioms small_counts
#print axioms mod_nine_zero
#print axioms ramified_nonsplit
#print axioms reduced_cubic
#print axioms denominator_obstruction_example
#print axioms additive_boundary
end ThreeCubesResearch.ParallelOriginSmallPrimes
