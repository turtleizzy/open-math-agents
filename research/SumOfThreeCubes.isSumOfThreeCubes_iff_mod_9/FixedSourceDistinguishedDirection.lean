import FixedSourceExceptionalSelfImage

/-! Original coordinates of the everywhere-defined rational self-lift
direction. Its tangent denominator retains old all-unit boundary primes. -/
namespace ThreeCubesResearch.FixedSourceDistinguishedDirection
open CubicPath CubicGapExceptionalTangentChart TangentPencil
variable {K : Type*} [CommRing K]

def dir (x y z : K) : Point K := ![x*(z^3-y^3),y*(x^3-z^3),z*(y^3-x^3),0]

theorem direction (n x y z : K) :
    let u := U x z; let v := J x y z; let k := twist x y z
    let a := surface n u; let b := 3*mix n u v; let c := 3*mix n v u; let d := surface n v
    let g := 3*x^2*z^8*(x^3+z^3)^2*(x^3+y^3+z^3)
    lin (3*d-b*k) (3*a*k-c) u v = scale g (dir x y z) := by
  funext i; fin_cases i <;> dsimp [dir,lin,scale,U,V,J,twist,q₁,q₂,cross,surface,mix] <;> ring

theorem fields (n x y z e : K) :
    surface n (dir x y z)=(x^3+y^3+z^3)*(x^3-y^3)*(x^3-z^3)*(y^3-z^3) ∧
    mix n (dir x y z) (O x y z e)=
      (x^3+y^3+z^3)*(x^3*y^3+x^3*z^3+y^3*z^3)-9*x^3*y^3*z^3 := by
  constructor <;> dsimp [dir,O,surface,mix] <;> ring

theorem denominator (n x y z e : K) (h : x^3+y^3+z^3=n*e^3) :
    third n (O x y z e) (dir x y z) 3=n*e^4*(x^3-y^3)*(x^3-z^3)*(y^3-z^3) := by
  dsimp only [third]
  rw [(fields n x y z e).1,h]
  dsimp [O,dir]; ring

theorem unit_numerator {L : Type*} [Field L] (n x y z : L) (h3 : (3:L)≠0)
    (hx : x≠0) (hy : y≠0) (hz : z≠0) (h : x^3+y^3+z^3=0) :
    ∃ i, third n (O x y z 0) (dir x y z) i≠0 := by
  have h9 : (9:L)≠0 := by rw [show (9:L)=3*3 by norm_num]; exact mul_ne_zero h3 h3
  have hq : mix n (dir x y z) (O x y z 0)≠0 := by
    rw [(fields n x y z 0).2,h,zero_mul,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h9 (pow_ne_zero _ hx)) (pow_ne_zero _ hy)) (pow_ne_zero _ hz))
  have main : ∀ i, third n (O x y z 0) (dir x y z) i= -(3*mix n (dir x y z) (O x y z 0))*(dir x y z i) := by
    intro i
    dsimp only [third]
    rw [(fields n x y z 0).1,h]
    ring
  by_contra! bad
  have h0 := bad 0
  have h1 := bad 1
  rw [main] at h0 h1
  have nz := neg_ne_zero.mpr (mul_ne_zero h3 hq)
  have d0 := (mul_eq_zero.mp h0).resolve_left nz
  have d1 := (mul_eq_zero.mp h1).resolve_left nz
  change x*(z^3-y^3)=0 at d0
  change y*(x^3-z^3)=0 at d1
  have u := (mul_eq_zero.mp d0).resolve_left hx
  have v := (mul_eq_zero.mp d1).resolve_left hy
  apply (mul_ne_zero h3 (pow_ne_zero 3 hx))
  linear_combination h+u+2*v

#print axioms direction
#print axioms fields
#print axioms denominator
#print axioms unit_numerator
end ThreeCubesResearch.FixedSourceDistinguishedDirection
