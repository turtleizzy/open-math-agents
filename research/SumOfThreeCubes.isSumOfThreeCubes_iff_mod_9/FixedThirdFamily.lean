import FixedThirdCancellation

/-! A parametrized cancellation with the third coordinate free. Both the
nonintegral input and the integral output solve exactly the same equation. -/

namespace ThreeCubesResearch.FixedThirdFamily

/-- The four coordinates are obtained by splitting prescribed sums and
differences of the same parity. -/
theorem parameters {p e f : ℤ} (factor : 12*e*f=p^6-1) (a b : ℤ) :
    let d := a*b
    let r := e*a^2+f*b^2
    let t := f*b^2-e*a^2
    3*(r^2-t^2)=(p^6-1)*d^2 := by
  dsimp;linear_combination (a*b)^2*factor

theorem pair_identity {p e f a b : ℤ} (factor : 12*e*f=p^6-1)
    (po : p%2=1) (eo : e%2=1) (fe : f%2=0) (ao : a%2=1) (bo : b%2=1) :
    let d := a*b
    let r := e*a^2+f*b^2
    let t := f*b^2-e*a^2
    let A := (d+r)/2
    let B := (d-r)/2
    let X := (p^3*d+t)/2
    let Y := (p^3*d-t)/2
    X+Y=p^3*d ∧ X-Y=t ∧ A+B=d ∧ A-B=r ∧ X^3+Y^3=p^3*(A^3+B^3) := by
  let d := a*b
  let r := e*a^2+f*b^2
  let t := f*b^2-e*a^2
  have parity (v : ℤ) (n : ℤ) (h : v%2=n) : (v:ZMod 2)=(n:ZMod 2) := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).2
    change v%2=n%2
    omega
  have pd : d%2=1 := by
    apply (ZMod.intCast_eq_intCast_iff d 1 2).1
    simp [d,parity _ _ ao,parity _ _ bo]
  have pr : r%2=1 := by
    apply (ZMod.intCast_eq_intCast_iff r 1 2).1
    simp [r,parity _ _ eo,parity _ _ fe,parity _ _ ao]
  have pt : t%2=1 := by
    apply (ZMod.intCast_eq_intCast_iff t 1 2).1
    simp [t,parity _ _ eo,parity _ _ fe,parity _ _ ao]
  have p3d : (p^3*d)%2=1 := by
    apply (ZMod.intCast_eq_intCast_iff (p^3*d) 1 2).1
    simp [parity _ _ po,parity _ _ pd]
  let A := (d+r)/2
  let B := (d-r)/2
  let X := (p^3*d+t)/2
  let Y := (p^3*d-t)/2
  change X+Y=_ ∧ X-Y=t ∧ A+B=d ∧ A-B=r ∧ _
  have su : X+Y=p^3*d := by dsimp [X,Y];omega
  have di : X-Y=t := by dsimp [X,Y];omega
  have su' : A+B=d := by dsimp [A,B];omega
  have di' : A-B=r := by dsimp [A,B];omega
  refine ⟨su,di,su',di',?_⟩
  have recur (x y : ℤ) : 4*(x^3+y^3)=(x+y)^3+3*(x+y)*(x-y)^2 := by ring
  have I := recur X Y
  have J := recur A B
  rw [su,di] at I
  rw [su',di'] at J
  have C : 3*(r^2-t^2)=(p^6-1)*d^2 := parameters factor a b
  linarith only [show 4*(X^3+Y^3-p^3*(A^3+B^3))=0 by linear_combination I-p^3*J-p^3*d*C]

/-- A fixed common scaling of the two coordinates and the third coordinate
can be chosen independently. -/
theorem scale {p A B X Y : ℤ} (pair : X^3+Y^3=p^3*(A^3+B^3)) (g w : ℤ) :
    (g*X)^3+(g*Y)^3+(p*w)^3=p^3*((g*A)^3+(g*B)^3+w^3) := by
  linear_combination g^3*pair

end ThreeCubesResearch.FixedThirdFamily
