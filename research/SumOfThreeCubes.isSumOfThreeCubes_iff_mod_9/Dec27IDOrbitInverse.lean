import Dec27IDOrbit

/-! A polynomial lift of every triple to the rational-root branch. -/
namespace ThreeCubesResearch.ID.Orbit

set_option maxHeartbeats 2400000 in
theorem inverse {R : Type} [CommRing R] (x y z : R) :
    let n := x^3+y^3+z^3
    let s := x+y
    let q := x^2-x*y+y^2
    let a := 3*z^2*(x-2*y)
    let b := 12*y*z
    let c := 3*z^2*x
    let e := 2*s^2*q+3*s*z^3
    let f := -3*z^3*(x-y)
    let r := 4*s*q*z
    let w := 2*s^2*q
    a^2=b*f+c^2 ∧
    V n a b c e f=4*w^3-3*U n b c e f*w ∧
    2*w*(U n b c e f-4*w^2)=3*r^3 ∧
    D n a b c e f*s=3*r^2 ∧
    D n a b c e f*z=U n b c e f-4*w^2 ∧
    H n a b c e f=288*s^2*q^3*z^3*(x-y) := by
  dsimp [D,H,U,V]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

#print axioms inverse

end ThreeCubesResearch.ID.Orbit
