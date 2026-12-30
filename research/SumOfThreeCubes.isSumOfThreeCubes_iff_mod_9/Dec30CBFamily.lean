import Dec30CBTest
import Dec30NXFStable
import Dec30NXTLabels

/-! An integral family on the linear branch, with the third coordinate free. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2500000

namespace Family

def radius (b : ℤ) := 3*(1+b+b^2)
def first (b : ℤ) := -1+3*b+6*b^2+b^3
def second (b : ℤ) := 1+6*b+3*b^2-b^3

variable {k b r n z : ℤ}

theorem h (b : ℤ) : H (1+2*b) (-2-b)=radius b := by unfold H radius;ring

theorem radius_pos (b : ℤ) : 0<radius b := by
  unfold radius
  nlinarith [sq_nonneg (2*b+1)]

theorem identities (b : ℤ) :
    first b^3+second b^3=b*(b+1)*radius b^3 ∧
    A (b*radius b^3) (b^2*radius b^3) (1+2*b) (-2-b)=b*radius b^3*first b ∧
    B (b*radius b^3) (b^2*radius b^3) (1+2*b) (-2-b)=b*radius b^3*second b := by
  unfold first second radius A B H
  constructor
  · ring
  constructor <;> ring

theorem pair (e : b=k^3-1) (i : 3 ∣ k) : IsCoprime (1+2*b) (-2-b) := by
  obtain ⟨m,h⟩ := i
  rw [e,h]
  exact ⟨-1-18*m^3,-36*m^3,by ring⟩

theorem row (e : b=k^3-1) (r0 : r=radius b) (n0 : n=z^3+b*(k*r)^3) :
    Row n (b*r^3) (b^2*r^3) (z^3) (b*r^2*z) ∧ first b^3+second b^3+z^3=n := by
  refine ⟨⟨?_,by ring⟩,?_⟩
  · linear_combination b*r^3*e-n0
  rw [(identities b).1,← r0]
  linear_combination b*r^3*e-n0

theorem output (e : b=k^3-1) (i : 3 ∣ k) (r0 : r=radius b)
    (n0 : n=z^3+b*(k*r)^3) :
    Hit n (b*r^3) (b^2*r^3) (b*r^2*z) (1+2*b) (-2-b) (b*r^3) ∧
    L (b*r^3) (b^2*r^3) (1+2*b) (-2-b)=0 ∧
    A (b*r^3) (b^2*r^3) (1+2*b) (-2-b)=b*r^3*first b ∧
    B (b*r^3) (b^2*r^3) (1+2*b) (-2-b)=b*r^3*second b ∧
    b*r^2*z*H (1+2*b) (-2-b)=b*r^3*z := by
  have bn : b≠0 := by
    obtain ⟨j,hj⟩ := i
    rw [e,hj]
    intro f
    have c : 27*j^3=1 := by linear_combination f
    omega
  have rn : 0<r := r0.symm ▸ radius_pos b
  have hx := (identities b).2.1
  have hy := (identities b).2.2
  rw [← r0] at hx hy
  have hz : b*r^2*z*H (1+2*b) (-2-b)=b*r^3*z := by rw [h,← r0];ring
  obtain ⟨p,v⟩ := row e r0 n0
  refine ⟨⟨pair e i,by positivity,⟨_,hx⟩,⟨_,hy⟩,⟨_,hz⟩,?_⟩,
    by unfold L;ring,hx,hy,hz⟩
  rw [← level p,hx,hy,hz]
  linear_combination (b*r^3)^3*v

#print axioms identities
#print axioms output
end Family

end ThreeCubesResearch.Bridge
