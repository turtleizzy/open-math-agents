import Dec27GEPrincipal

/-! The source of the principal generator and the two-term norm transfer. -/

namespace ThreeCubesResearch.Dec27GE.Principal

def a (n : ℤ) := 3*n+1
def D (n : ℤ) := 1+9*d n
def J (n : ℤ) := (3*n)^2-3*n+1
def P (n : ℤ) := (3*n)^3-9*n+1
def Q (n : ℤ) := 9*n*(3*n-1)

theorem curve (n : ℤ) :
    D n = (a n)^3 - 9*a n + 9 ∧ (a n)^3-D n = 27*n := by
  unfold a D d h
  constructor <;> ring

theorem pair (n : ℤ) : P n + Q n = D n ∧
    (P n)^2-P n*Q n+(Q n)^2 = (J n)^3 ∧
    (P n)^3+(Q n)^3 = D n*(J n)^3 := by
  unfold P Q J D d h
  constructor
  · ring
  constructor <;> ring

theorem factors (A : ℤ) :
    let C := A^3-9*A+9
    C-A^3 = -9*(A-1) ∧ C-(A-3)^3 = 9*(A-2)^2 ∧
      C+(2*A-3)^3 = 9*(A-1)^2*(A-2) := by
  dsimp only
  constructor
  · ring
  constructor <;> ring

theorem join {R : Type*} [CommRing R] (d x y z : R) :
    let H := d*z^3-y^3
    let X := d*z^2-x*y
    let Y := x*z-y^2
    H*(x^3+d*y^3+d^2*z^3-3*d*x*y*z) = X^3+d*Y^3 := by
  dsimp only
  ring

theorem obstruction (n x y k : ℤ) (h : x^3+D n*y^3 = 9*k+3) :
    9 ∣ x^3+y^3-3 := by
  refine ⟨k-d n*y^3, ?_⟩
  unfold D at h
  linear_combination h

def W (A t : ℤ) :=
    A^5+2*A^4-9*A^3-9*A^2+21*A+
    t*(A^4+2*A^3-6*A^2-6*A+6) + t^2*(A^3+2*A^2-3*A-3)

theorem W_gen (n t : ℤ) :
    W (a n) t =
      9*(alpha n).x + 9*(alpha n).y*t + 3*(alpha n).z*(1+t+t^2) := by
  dsimp only [W,a,alpha]
  ring

theorem origin (A t : ℤ) :
    W A t*(t-A)^3*(t-A+3)+27*(t+2*A-3)^2 =
      (t^3-(A^3-9*A+9))*
      (-A^6+A^5+6*A^4-3*A^2+9*A-27+
        t*(3*A^5-15*A^3+6*A^2+6*A+18)+
        t^2*(-3*A^4-3*A^3+12*A^2-3*A-3)+t^3*(A^3+2*A^2-3*A-3)) := by
  unfold W
  ring

theorem diag (n x b : ℤ) (h : x^3+D n*(J n*b)^3=n) :
    (P n*b)^3+(Q n*b)^3+x^3=n := by
  linear_combination h + b^3*(pair n).2.2

theorem residue (x : ℤ) :
    ∃ q r : ℤ, x^3=9*q+r ∧ -1≤r ∧ r≤1 := by
  let b := (x+1)/3
  let c := x-3*b
  refine ⟨3*b^3+3*b^2*c+b*c^2,c^3,?_,?_⟩
  · unfold c
    ring
  · have h : c = -1 ∨ c = 0 ∨ c = 1 := by unfold c b; omega
    rcases h with h|h|h <;> rw [h] <;> decide

theorem bad_three (n x y k : ℤ) : x^3+D n*y^3 ≠ 9*k+3 := by
  intro h
  obtain ⟨q,hq⟩ := obstruction n x y k h
  obtain ⟨r,a,hx,h₁,h₂⟩ := residue x
  obtain ⟨s,b,hy,h₃,h₄⟩ := residue y
  omega

#print axioms curve
#print axioms pair
#print axioms factors
#print axioms join
#print axioms obstruction
#print axioms W_gen
#print axioms origin
#print axioms diag
#print axioms residue
#print axioms bad_three

end ThreeCubesResearch.Dec27GE.Principal
