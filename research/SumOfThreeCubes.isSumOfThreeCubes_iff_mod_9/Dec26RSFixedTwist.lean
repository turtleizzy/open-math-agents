import Dec26RSIntegralPell

/-! The fixed-twist seed and exact addition formulas after clearing denominators.
The local, prime-selection and independence arguments are separate. -/
namespace ThreeCubesResearch.RaySufficiency.FixedTwist

open IntegralPell
variable {R : Type*} [CommRing R]

theorem assigned {n k q S u w : R} (hn : n=S^3+3*k*q^2*(2*S-u-w)) :
    S^3+6*k*q^2*S-3*k*q^2*(u+w)-n=0 := by rw [hn]; ring

theorem squareTest {n a S m v : R} (hn : n=S^3+3*a*m)
    (hv : v^2=(2*S-m)^2+4*a) :
    (3*a*v)^2=(S^3+6*a*S-n)^2+36*a^3 := by
  rw [hn,mul_pow,hv]
  ring

def X (b h S z : R) := b*(S^2+S*z)+h^2
def d (b h S z : R) := X b h S z+b*z^2
def L (b h S z : R) := d b h S z*(b*S^2+h^2)
def Z (b h S z B : R) := z-(S-z)*d b h S z*B^2

theorem seed {n k q S z : R} (hn : n=S^3+3*k*q^2*(S-z)) :
    (3*k*q*d (3*k) (3*k*q) S z)^2=curve n k z (X (3*k) (3*k*q) S z) ∧
    L (3*k) (3*k*q) S z=(X (3*k) (3*k*q) S z)^2-(3*k)^2*n*z ∧
    (S-z)*d (3*k) (3*k*q) S z=3*k*(n-z^3) := by
  rw [hn]
  unfold curve L d X
  constructor
  · ring
  constructor <;> ring

theorem localRoot (b h S z t : R) :
    X b h S z-b*(t^2+z*t)=b*(S-t)*(S+t+z)+h^2 := by
  unfold X
  ring

theorem firstTotal {b h S z A B : R}
    (ha : A^2=1+d b h S z*B^2) :
    S-Z b h S z B=(S-z)*A^2 := by
  unfold Z
  rw [ha]
  ring

def H (x y l A B : R) := A^6-3*x*A^4*B^2+3*l*A^2*B^4-y^2*B^6
def xs (x y l A B : R) := x*A^4-2*l*A^2*B^2+y^2*B^4
def xz (x l A B : R) := A^4-2*x*A^2*B^2+l*B^4

set_option maxHeartbeats 800000 in
theorem numerators {b h S z A B : R} (ha : A^2=1+d b h S z*B^2) :
    xs (X b h S z) (h*d b h S z) (L b h S z) A B =
      b*A^2*(S^2+S*Z b h S z B)+h^2 ∧
    xz (X b h S z) (L b h S z) A B =
      b*B^2*(z^2+z*Z b h S z B)+1 := by
  unfold xs xz
  rw [show A^4=(A^2)^2 by ring,ha]
  unfold Z L d X
  constructor <;> ring

theorem secondNumerator {b h S z A B : R} (ha : A^2=1+d b h S z*B^2) :
    xz (X b h S z) (L b h S z) A B+b*B^2*(Z b h S z B)^2 =
      H (X b h S z) (h*d b h S z) (L b h S z) A B := by
  unfold xz H
  rw [show A^6=(A^2)^3 by ring,show A^4=(A^2)^2 by ring,ha]
  unfold Z L d X
  ring

theorem difference (x y l A B : R) :
    B^2*xs x y l A B-A^2*xz x l A B= -H x y l A B := by
  unfold xs xz H
  ring

theorem slope (x y l A B : R) :
    (A^3-y*B^3)*(B^2*xs x y l A B-A^2*xz x l A B)=
      (y*B^3-A^3)*H x y l A B := by rw [difference]; ring

theorem sumX (x y l A B : R) :
    (A^3-y*B^3)^2-B^2*xs x y l A B-A^2*xz x l A B =
      (A*B)^2*(x*A^2-2*y*A*B+l*B^2) := by
  unfold xs xz
  ring

theorem sumY (x y l A B : R) :
    (A^3-y*B^3)*(xs x y l A B-A^2*(x*A^2-2*y*A*B+l*B^2))-y*H x y l A B*B =
      A^3*B*(y*A^3-3*l*A^2*B+3*y*x*A*B^2-y^2*B^3) := by
  unfold xs H
  ring

theorem outputFactor {b h S z A B : R} (ha : A^2=1+d b h S z*B^2) :
    X b h S z*A^2-2*(h*d b h S z)*A*B+L b h S z*B^2+b*(Z b h S z B)^2 =
    d b h S z*((A-h*B)^2+b*(S-z)^2*A^2*B^2) := by
  rw [show (A-h*B)^2=A^2-2*h*A*B+h^2*B^2 by ring,ha]
  unfold Z L d X
  ring

#print axioms assigned
#print axioms squareTest
#print axioms seed
#print axioms localRoot
#print axioms firstTotal
#print axioms numerators
#print axioms secondNumerator
#print axioms difference
#print axioms slope
#print axioms sumX
#print axioms sumY
#print axioms outputFactor

end ThreeCubesResearch.RaySufficiency.FixedTwist
