import Dec29FXMonic

/-!
Algebra of the binary index form. In a power basis with r^3 = p*r - q,
the index of b*r + c*r^2 has sign convention det(1,α,α^2).
The divided-power coordinates a,3*b,3*c,d give the reduced discriminant
and the usual covariants mapping z^3 = f(x,y) to a Mordell curve.
No class-field or Selmer group arguments are formalized here.
-/

namespace ThreeCubesResearch.FX.Binary

theorem power_index {R : Type*} [CommRing R] (p q a b c : R) :
    det3 1 a (a^2-2*b*c*q)
         0 b (2*a*b+2*b*c*p-c^2*q)
         0 c (b^2+2*a*c+c^2*p) = b^3 - p*b*c^2 + q*c^3 := by
  unfold det3
  ring

def dividedDisc {R : Type*} [CommRing R] (a b c d : R) : R :=
  a^2*d^2 - 3*b^2*c^2 + 4*a*c^3 + 4*b^3*d - 6*a*b*c*d

def dividedCubic {R : Type*} [CommRing R] (a b c d x y : R) : R :=
  a*x^3 + 3*b*x^2*y + 3*c*x*y^2 + d*y^3

def indexH {R : Type*} [CommRing R] (a b c d x y : R) : R :=
  (b^2-a*c)*x^2 + (b*c-a*d)*x*y + (c^2-b*d)*y^2

def indexG {R : Type*} [CommRing R] (a b c d x y : R) : R :=
  (a*x^2+2*b*x*y+c*y^2) * ((b*c-a*d)*x+2*(c^2-b*d)*y)
  - (b*x^2+2*c*x*y+d*y^2) * (2*(b^2-a*c)*x+(b*c-a*d)*y)

theorem normalizations (a b c d : ℤ) :
    disc a (3*b) (3*c) d = -27 * dividedDisc a b c d := by
  unfold disc dividedDisc
  ring

theorem covariants {R : Type*} [CommRing R] (a b c d x y : R) :
    indexG a b c d x y ^ 2 =
      4 * indexH a b c d x y ^ 3 + dividedDisc a b c d * dividedCubic a b c d x y ^ 2 := by
  unfold indexG indexH dividedDisc dividedCubic
  ring

theorem power_coordinates {R : Type*} [CommRing R] (u W V : R) :
    indexH 1 0 (-3*u*W) (9*u^2*V) 1 0 = 3*u*W ∧
    indexG 1 0 (-3*u*W) (9*u^2*V) 1 0 = -9*u^2*V ∧
    dividedDisc 1 0 (-3*u*W) (9*u^2*V) = -27*u^3*(4*W^3-3*u*V^2) := by
  unfold indexH indexG dividedDisc
  constructor
  · ring
  constructor <;> ring

theorem pair_mordell {u W V Q : ℚ} (hu : u ≠ 0) :
    (9/2*u^2*V)^2 = (3*u*W)^3 - 27/4*u^3*Q ↔
    4*W^3-3*u*V^2 = Q := by
  have h :
      (9/2*u^2*V)^2 - ((3*u*W)^3 - 27/4*u^3*Q) =
      (-27/4)*u^3*((4*W^3-3*u*V^2)-Q) := by ring
  rw [← sub_eq_zero, h, mul_eq_zero, sub_eq_zero]
  simp [hu]

#print axioms power_index
#print axioms normalizations
#print axioms covariants
#print axioms power_coordinates
#print axioms pair_mordell

end ThreeCubesResearch.FX.Binary

namespace ThreeCubesResearch.FX.Binary

def mixed {R : Type*} [CommRing R] (a b c d x y s t : R) : R :=
  a*x^2*s+b*(x^2*t+2*x*y*s)+c*(2*x*y*t+y^2*s)+d*y^2*t

theorem cubic_basis {R : Type*} [CommRing R] (a b c d x y s t U V : R) :
    dividedCubic a b c d (x*U+s*V) (y*U+t*V) =
    dividedCubic (dividedCubic a b c d x y)
      (mixed a b c d x y s t) (mixed a b c d s t x y)
      (dividedCubic a b c d s t) U V := by
  unfold dividedCubic mixed
  ring

theorem H_basis {R : Type*} [CommRing R] (a b c d x y s t : R) :
    (mixed a b c d x y s t)^2 -
      dividedCubic a b c d x y * mixed a b c d s t x y =
      (x*t-y*s)^2 * indexH a b c d x y := by
  unfold dividedCubic mixed indexH
  ring

set_option maxHeartbeats 3000000 in
theorem G_basis {R : Type*} [CommRing R] (a b c d x y s t : R) :
    let A := dividedCubic a b c d x y
    let B := mixed a b c d x y s t
    let C := mixed a b c d s t x y
    let D := dividedCubic a b c d s t
    3*A*B*C - A^2*D - 2*B^3 = (x*t-y*s)^3 * indexG a b c d x y := by
  dsimp only
  unfold dividedCubic mixed indexG
  ring

#print axioms cubic_basis
#print axioms H_basis
#print axioms G_basis

end ThreeCubesResearch.FX.Binary
