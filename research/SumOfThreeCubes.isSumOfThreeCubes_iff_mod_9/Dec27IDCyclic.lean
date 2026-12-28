import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! A rational order-three symmetry of the cubic on a plane through the origin.
All identities are homogeneous and use integer coordinates. -/

namespace ThreeCubesResearch.ID.Cyclic

def delta (a b c : ℤ) : ℤ := 4*a^3*b^3 - (a^3+b^3-c^3)^2

def F (x y z : ℤ) : ℤ := x^3+y^3+z^3

def polar (x y z u v w : ℤ) : ℤ := x^2*u+y^2*v+z^2*w

def B (a b c x y z : ℤ) : ℤ := (b^3-c^3)*x+a^2*(b*y-c*z)

variable {a b c d x y z : ℤ}

theorem mixed (hp : a*x+b*y+c*z=0) :
    polar (B a b c x y z) (B b c a y z x) (B c a b z x y) x y z =
    -delta a b c * F x y z := by
  unfold polar B delta F
  linear_combination
    ((-a^3+2*b^3+2*c^3)*(a*x)^2 + (-b^3+2*c^3+2*a^3)*(b*y)^2 +
      (-c^3+2*a^3+2*b^3)*(c*z)^2 + (a^3+b^3-4*c^3)*a*b*x*y +
      (b^3+c^3-4*a^3)*b*c*y*z + (c^3+a^3-4*b^3)*c*a*z*x) * hp

set_option maxHeartbeats 1000000 in
theorem companion (hp : a*x+b*y+c*z=0) :
    F (B a b c x y z) (B b c a y z x) (B c a b z x y) =
    -delta a b c * polar x y z (B a b c x y z) (B b c a y z x) (B c a b z x y) := by
  unfold polar B delta F
  linear_combination
    (-(a*x+b*y+c*z) * (a*x*(b^3-c^3)*(a^3-b^3-c^3) +
      b*y*(c^3-a^3)*(b^3-c^3-a^3) + c*z*(a^3-b^3)*(c^3-a^3-b^3))) * hp

theorem period (hp : a*x+b*y+c*z=0) :
    B a b c (B a b c x y z) (B b c a y z x) (B c a b z x y) =
      -delta a b c * x := by
  unfold B delta
  linear_combination (-a^2*(a^3-b^3-c^3)) * hp

theorem plane (a b c x y z : ℤ) :
    a*B a b c x y z + b*B b c a y z x + c*B c a b z x y = 0 := by
  unfold B
  ring

theorem rotation (hp : a*x+b*y+c*z=0) (hd : 3*d^2 = delta a b c) :
    F (B a b c x y z-d*x) (B b c a y z x-d*y) (B c a b z x y-d*z) =
      (2*d)^3*F x y z := by
  have he := mixed hp
  have hf := companion hp
  rw [← hd] at he hf
  unfold F polar at *
  linear_combination hf - 3*d * he

theorem preserve {u v w : ℤ} (hp : a*x+b*y+c*z=0) (hd : 3*d^2 = delta a b c)
    (hd0 : d≠0)
    (hu : 2*d*u=B a b c x y z-d*x)
    (hv : 2*d*v=B b c a y z x-d*y)
    (hw : 2*d*w=B c a b z x y-d*z) :
    F u v w=F x y z := by
  apply mul_left_cancel₀ (show (2*d)^3 ≠ 0 by positivity)
  have h := rotation hp hd
  rw [← hu, ← hv, ← hw] at h
  unfold F at *
  linear_combination h

#print axioms mixed
#print axioms companion
#print axioms period
#print axioms plane
#print axioms rotation
#print axioms preserve

end ThreeCubesResearch.ID.Cyclic
