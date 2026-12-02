import TangentPencil

/-! Polar identities for choosing a tangent plane through a prescribed point
of the Fermat boundary. The finite-field existence step additionally uses
the Hasse–Weil bound on the cubic cover of a conic. -/
namespace ThreeCubesResearch.PrescribedBoundaryPolar

open CubicPath TangentPencil

variable {R : Type*} [CommRing R]

/-- On the conic b·x²=0 through b, twice the cubic has quadratic term
3 b·v² and cubic term 2∑v³, with v=x−b. -/
theorem conic_expansion {b c d x y z : R} (boundary : b^3+c^3+d^3=0)
    (conic : b*(b+x)^2+c*(c+y)^2+d*(d+z)^2=0) :
    2*((b+x)^3+(c+y)^3+(d+z)^3)=3*(b*x^2+c*y^2+d*z^2)+2*(x^3+y^3+z^3) := by
  linear_combination 3*conic-boundary

/-- The tangent direction (c²,−b²,0) has nonzero second term if all
three boundary coordinates are units. -/
theorem transverse_quadratic {b c d : R} (boundary : b^3+c^3+d^3=0) :
    b*(c^2)^2+c*(-b^2)^2= -b*c*d^3 := by
  linear_combination b*c*boundary

/-- The explicit branch x=ω² y of the polar quadric at a flex. -/
theorem flex_branch {n w y z h : R} (root : w^3=1)
    (curve : 2*y^3+z^3=n*h^3) :
    let B : Point R := ![1,-w,0,0]
    let P : Point R := ![w^2*y,y,z,h]
    On n P ∧ mix n P B=0 ∧ mix n B P=2*w^2*y := by
  dsimp [On,mix]
  constructor
  · linear_combination (w^3+1)*y^3*root+curve
  constructor
  · linear_combination w*y^2*root
  · ring

/-- At a boundary root the tangent map reduces to the indicated
multiple of the point itself. -/
theorem at_boundary {n : R} {B P : Point R} (on : On n B) :
    third n P B=scale (-3*mix n B P) B := by
  have zero : surface n B=0 := sub_eq_zero.mpr on
  funext i
  simp [third,scale,zero]

#print axioms conic_expansion
#print axioms transverse_quadratic
#print axioms flex_branch
#print axioms at_boundary

end ThreeCubesResearch.PrescribedBoundaryPolar
