import AffineTargetSections

/-! Rational flexes and local valuations of rational two-torsion. -/
namespace ThreeCubesResearch.RadialRationalTorsion

theorem flex_hessian {R : Type*} [CommRing R] (C J n h s w : R) :
    (-6*n*w)*((6*C*h)*(6*J*h)-(6*J*s)^2)=
      -216*J*n*w*(C*h^2-J*s^2) := by ring

/-- A rational flex away from the boundary forces the plane z=0
and the same fiber contains a cube summand on its own. -/
theorem affine_flex {I J n h s : ℚ} (hj : J≠0) (hh : h≠0)
    (hf : (I^3+J^3/4)*h^2=J*s^2)
    (hn : n=(I^3+J^3/4)*h^3+3*J*h*s^2) :
    I=0 ∧ n=(J*h)^3 := by
  have eq : (2*s/(J*h))^2=4*(I/J)^3+1 := by
    field_simp
    linear_combination -4*hf
  have hi : I=0 := (div_eq_zero_iff.mp (AffineTargetSections.plus_curve eq)).resolve_right hj
  refine ⟨hi, ?_⟩
  rw [hi] at hf hn
  linear_combination hn-3*h*hf

/-- The two other flexes at infinity are rational precisely on
the plane I/J=−1. This is the necessary direction. -/
theorem boundary_flex {I J h s : ℚ} (hj : J≠0) (hh : h≠0)
    (hf : (I^3+J^3/4)*h^2+3*J*s^2=0) : I= -J := by
  have eq : (18*s/(J*h))^2=4*(-3*(I/J))^3-27 := by
    field_simp
    linear_combination 108*hf
  have ha := (AffineTargetSections.minus_curve eq).1
  field_simp at ha
  linarith

theorem boundary_converse {R : Type*} [CommRing R] (J h s : R) :
    (4*(-J)^3+J^3)*h^2+12*J*s^2 = 3*J*(2*s-J*h)*(2*s+J*h) := by ring

/-- From C r³=n, the valuations of a rational two-torsion mark
are nonnegative at 2 with J even and at 3 for all J. -/
theorem center_unit_or_simple (a c b : ℤ) (ha : 0≤a) (hc : c≤1)
    (eq : a=c+3*b) : 0≤b := by omega

/-- When J is odd, C has dyadic valuation -2 and Jr/2 is integral. -/
theorem center_dyadic_odd (a b : ℤ) (ha : 0≤a) (eq : a= -2+3*b) :
    1≤b := by omega

/-- At any other pole of r, its centered coefficient has valuation
strictly larger than the level, giving formal reduction of integral marks. -/
theorem center_pole (a c b : ℤ) (hb : b<0) (eq : a=c+3*b) : a<c := by omega

end ThreeCubesResearch.RadialRationalTorsion
#print axioms ThreeCubesResearch.RadialRationalTorsion.flex_hessian
#print axioms ThreeCubesResearch.RadialRationalTorsion.affine_flex
#print axioms ThreeCubesResearch.RadialRationalTorsion.boundary_flex
#print axioms ThreeCubesResearch.RadialRationalTorsion.boundary_converse
#print axioms ThreeCubesResearch.RadialRationalTorsion.center_unit_or_simple
#print axioms ThreeCubesResearch.RadialRationalTorsion.center_dyadic_odd
#print axioms ThreeCubesResearch.RadialRationalTorsion.center_pole
