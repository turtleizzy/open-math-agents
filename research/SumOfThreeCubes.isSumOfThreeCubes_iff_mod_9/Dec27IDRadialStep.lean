import Dec27IDRadialEquality

/-! Repeating the tangent in the plane through the affine origin. -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

def U (m l : ℤ) := 3*l*(m+l)
def V (m l : ℤ) := -(m^2+m*l+l^2)
def D (m l : ℤ) := 2*m^2+2*m*l-l^2
def gap (m l : ℤ) := -9*(m-l)*(m+l)^3

def numerator (A B : Point ℤ) (m l : ℤ) (i : Fin 4) :=
  U m l*B 3*A i+V m l*A 3*B i

def step (A B : Point ℤ) (m l : ℤ) : Point ℤ :=
  ![numerator A B m l 0,numerator A B m l 1,numerator A B m l 2,D m l*A 3*B 3]

variable {n m l : ℤ} {A B C : Point ℤ}

private theorem coeff (m l : ℤ) :
    U m l^3+3*U m l^2*V m l+9*(m+l)*m*V m l^2+V m l^3=D m l^3 ∧
    3*(m+l)*m+V m l=D m l ∧
    U m l^2+6*(m+l)*m*V m l+V m l^2-D m l^2=gap m l := by
  unfold U V D gap
  constructor
  · ring
  constructor <;> ring

def Rate (n m l : ℤ) (A B : Point ℤ) :=
  l*mix n B A=n*(m-l)*B 3^2*A 3

theorem step_on (ha : On n A) (hb : On n B) (ht : mix n A B=0)
    (hr : Rate n m l A B) : On n (step A B m l) := by
  unfold On at ha hb ⊢
  unfold Rate at hr
  unfold mix at ht hr
  simp [step,numerator]
  have h := (coeff m l).1
  unfold U at h ⊢
  linear_combination (3*l*(m+l)*B 3)^3*ha+(V m l*A 3)^3*hb+
    3*(3*l*(m+l)*B 3)^2*(V m l*A 3)*ht+
    9*(m+l)*B 3*(V m l*A 3)^2*hr+n*A 3^3*B 3^3*h

theorem step_tangent (hb : On n B) (hr : Rate n m l A B) :
    mix n B (step A B m l)=0 := by
  unfold On at hb
  unfold Rate at hr
  unfold mix at hr ⊢
  simp [step,numerator,U]
  linear_combination 3*(m+l)*B 3*hr+V m l*A 3*hb+n*A 3*B 3^3*(coeff m l).2.1

theorem step_rate (hb : On n B) (ht : mix n A B=0) (hr : Rate n m l A B) :
    mix n (step A B m l) B=n*gap m l*A 3^2*B 3^3 := by
  unfold On at hb
  unfold Rate at hr
  unfold mix at hr ht ⊢
  simp [step,numerator,U]
  have h := (coeff m l).2.2
  unfold U at h
  linear_combination (3*l*(m+l)*B 3)^2*ht+
    6*(m+l)*B 3*V m l*A 3*hr+(V m l*A 3)^2*hb+n*A 3^2*B 3^3*h

#print axioms step_on
#print axioms step_tangent
#print axioms step_rate

end ThreeCubesResearch.ID.Radial
