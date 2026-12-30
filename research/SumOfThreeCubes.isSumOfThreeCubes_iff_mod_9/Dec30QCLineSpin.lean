import Dec30QCLineLift

/-! Eisenstein cubic directions and evaluation at a primitive third root. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {A : Type*} [CommRing A]

def size (a b : A) := a^2-a*b+b^2
def re (a b : A) := a^3+b^3-3*a*b^2
def im (a b : A) := 3*a*b*(a-b)
def real (u : Bool) (a b : A) := if u then im a b-re a b else re a b
def imag (u : Bool) (a b : A) := if u then -re a b else im a b
def twist (u : Bool) (w : A) := if u then w^2 else 1

theorem size_cube (u : Bool) (a b : A) :
    real u a b ^2-real u a b*imag u a b+imag u a b ^2=size a b ^3 := by
  cases u <;> simp only [real,imag,re,im,size,Bool.false_eq_true,if_false,if_true] <;> ring

theorem at_root {w : A} (hw : w^2+w+1=0) (u : Bool) (a b : A) :
    real u a b+w*imag u a b=twist u w*(a+b*w)^3 := by
  have e : re a b+w*im a b=(a+b*w)^3 := by
    unfold re im
    linear_combination (b^3*(1-w)-3*a*b^2)*hw
  cases u
  · simpa [real,imag,twist]
  · simp only [real,imag,twist,if_true]
    rw [←e]
    linear_combination (-re a b+im a b*(1-w))*hw

theorem conj {w : A} (hw : w^2+w+1=0) : (w^2)^2+w^2+1=0 := by
  linear_combination (w^2-w+1)*hw

theorem mult {w : A} (hw : w^2+w+1=0) (a b : A) :
    (a+w*b)*(a+w^2*b)=size a b := by
  unfold size
  linear_combination (a*b+(w-1)*b^2)*hw

theorem quad {w : A} (hw : w^2+w+1=0) (a b : A) :
    (a+w*b)^2-(a+w*b)*(a+w^2*b)+(a+w^2*b)^2=(a-2*b)*(a+b) := by
  have e : (a+w*b)+(a+w^2*b)=2*a-b := by linear_combination b*hw
  calc
    _ = ((a+w*b)+(a+w^2*b))^2-3*((a+w*b)*(a+w^2*b)) := by ring
    _ = _ := by rw [e,mult hw]; unfold size; ring

#print axioms size_cube
#print axioms at_root
#print axioms mult
#print axioms quad

end Line

end ThreeCubesResearch.QC
