import Dec27EqValuation

/-! Both signs of the quadratic square part impose cancellation at three. -/
namespace ThreeCubesResearch.EqualTests
open Matrix Dec26GCMatrix

def cut (B A r s : ℤ) (a u : ℚ) :=
  a*B*((s:ℚ)-r)+3*a*(6*(B:ℚ)^2+8*B*A+3*(A:ℚ)^2)-2*a*B*u-3*a^2*(4*B+3*A-a)

variable {B A r s x e v w : ℤ} {a u : ℚ}

set_option maxHeartbeats 900000

theorem plus (hw : ¬3∣w) (hu : w*u=3*(v:ℚ))
    (h : (mid B A (3*r) (3*s) (9*e):ℚ) - proj B A x (3*r) (3*s) (9*e) =
      6*cut B A (3*r) (3*s) a u) :
    3∣2*B^2*(x+A) := by
  apply rational_valuation (B:=B) (j:= -2*B*(-B*e*w+2*B*r*w-B*s*w-2*B*v+A*r*w-2*A*v))
    (k:= -2*B*(r*w-s*w+2*v)) ((B:ℚ)+A-a) hw
  unfold mid proj cut mark at h
  push_cast at h ⊢
  linear_combination -(w:ℚ)/3*h + 4*B*a*hu

theorem minus (hw : ¬3∣w) (hu : w*u=3*(v:ℚ))
    (h : (mid B A (3*r) (3*s) (9*e):ℚ) + proj B A x (3*r) (3*s) (9*e) =
      6*cut B A (3*r) (3*s) a u) :
    3∣2*B^2*(B-x+A) := by
  apply rational_valuation (B:=B) (j:=2*B*(B+A)*(s*w+2*v))
    (k:= -2*B*(r*w-s*w+2*v)) ((B:ℚ)+A-a) hw
  unfold mid proj cut mark at h
  push_cast at h ⊢
  linear_combination -(w:ℚ)/3*h + 4*B*a*hu

#print axioms plus
#print axioms minus

end ThreeCubesResearch.EqualTests
