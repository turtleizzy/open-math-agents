import Dec27NinthNorm

/-! The six factors at primitive ninth roots, grouped into the two relative norms. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {K : Type*} [CommRing K] {ω : K}

def form (u x y z : K) := x+y*u+z*u^2

def orbit (u ω x y z : K) :=
  form u x y z * form (u*ω) x y z * form (u*ω^2) x y z

theorem fourth (h : ω^2+ω+1=0) : (ω^2)^2=ω := by
  linear_combination (ω^2-ω)*h

theorem third (h : ω^2+ω+1=0) (u x y z : K) :
    orbit u ω x y z = x^3+u^3*y^3+(u^3)^2*z^3-3*u^3*x*y*z := by
  unfold orbit form
  rw [mul_assoc, mul_pow u ω 2,mul_pow u (ω^2) 2,fourth h]
  have e : ω^2= -ω-1 := by linear_combination h
  rw [e]
  linear_combination -(x+y*u+z*u^2)*(y*u-z*u^2)^2*h

theorem evaluate (h : ω^2+ω+1=0) {u : K} (hu : u^3=ω) (x y z : K) :
    orbit u ω x y z * orbit (u^2) ω x y z =
      (x^3-z^3)^2-(x^3-z^3)*(y^3-z^3-3*x*y*z)+(y^3-z^3-3*x*y*z)^2 := by
  rw [third h,third h, show (u^2)^3=(u^3)^2 by ring,hu,fourth h]
  have e : ω^2= -ω-1 := by linear_combination h
  rw [e]
  linear_combination -(y^3-z^3-3*x*y*z)^2*h

theorem product (u : K) (hu : u^6+u^3+1=0) (x y z : ℤ) :
    form u x y z * form (u^4) x y z * form (u^7) x y z *
    (form (u^2) x y z * form (u^5) x y z * form (u^8) x y z) = (cyclo x y z : K) := by
  have h : (u^3)^2+u^3+1=0 := by linear_combination hu
  have a := evaluate h (u:=u) rfl (x:K) (y:K) (z:K)
  unfold orbit at a
  rw [show u*u^3=u^4 by ring,show u*(u^3)^2=u^7 by ring,show u^2*u^3=u^5 by ring,
    show u^2*(u^3)^2=u^8 by ring] at a
  unfold cyclo left right
  push_cast
  exact a

#print axioms product

end ThreeCubesResearch.Ninth
