import Dec27IDRadialStop

/-! The discriminant of the Hessian of a restricted sum of three cubes. -/
namespace ThreeCubesResearch.ID.Radial.Plane
open CubicPath

def u (A B : Point ℤ) := A 1*B 2-A 2*B 1
def v (A B : Point ℤ) := A 2*B 0-A 0*B 2
def w (A B : Point ℤ) := A 0*B 1-A 1*B 0

def H (X Y : Point ℤ) (r s t : ℤ) :=
  r*X 1*Y 2+s*X 2*Y 0+t*X 0*Y 1

def disc (p q r : ℤ) := p^2+q^2+r^2-2*(p*q+q*r+r*p)

theorem hessian (A B : Point ℤ) (r s t : ℤ) :
    (H A B r s t+H B A r s t)^2-4*H A A r s t*H B B r s t =
    disc (r*u A B) (s*v A B) (t*w A B) := by
  unfold H u v w disc
  ring

theorem cubic_hessian (A B : Point ℤ) :
    C A*M B A-(M A B)^2 = H A A (u A B^2) (v A B^2) (w A B^2) ∧
    C A*C B-M A B*M B A = H A B (u A B^2) (v A B^2) (w A B^2)+
      H B A (u A B^2) (v A B^2) (w A B^2) ∧
    M A B*C B-(M B A)^2 = H B B (u A B^2) (v A B^2) (w A B^2) := by
  unfold C M H u v w
  constructor
  · ring
  constructor <;> ring

theorem cubic_discriminant (A B : Point ℤ) :
    (C A*C B-M A B*M B A)^2-4*(C A*M B A-M A B^2)*(M A B*C B-M B A^2) =
    disc (u A B^3) (v A B^3) (w A B^3) := by
  obtain ⟨h1,h2,h3⟩ := cubic_hessian A B
  rw [h1,h2,h3,hessian,←pow_succ,←pow_succ,←pow_succ]

variable {A B : Point ℤ} {n m l r s : ℤ}

theorem first_pair (hrs : IsCoprime r s) (ha : In r s A) (hb : In r s B) :
    v A B = -u A B := by
  unfold In at ha hb
  unfold u v
  by_cases hr : r=0
  · have hs : s ≠ 0 := by
      intro e
      obtain ⟨a,b,h⟩ := hrs
      simp [e,hr] at h
    have h0 := (mul_eq_zero.mp (by simpa [hr] using ha.symm : s*A 2=0)).resolve_left hs
    have h1 := (mul_eq_zero.mp (by simpa [hr] using hb.symm : s*B 2=0)).resolve_left hs
    simp [h0,h1]
  apply mul_left_cancel₀ hr
  linear_combination A 2*hb-B 2*ha

theorem polar (ha : On n A) (hb : On n B) (ht : mix n A B=0)
    (hr : Rate n m l A B) (hrs : IsCoprime r s) (hi : In r s A) (hj : In r s B) :
    l^4*(4*(u A B)^6+(w A B)^6) =
    n^4*A 3^6*B 3^6*(m-l)^2*l*(4*m+5*l) := by
  have h : C A=n*A 3^3 := ha
  have h' : C B=n*B 3^3 := hb
  have h0 : M A B=n*A 3^2*B 3 := sub_eq_zero.mp ht
  have h1 : l*M B A=n*m*B 3^2*A 3 := by
    unfold M
    unfold Rate mix at hr
    linear_combination hr
  have e := cubic_discriminant A B
  rw [first_pair hrs hi hj,h,h',h0] at e
  unfold disc at e
  have h2 : l^4*((n*A 3^3*(n*B 3^3)-n*A 3^2*B 3*M B A)^2-
      4*(n*A 3^3*M B A-(n*A 3^2*B 3)^2)*(n*A 3^2*B 3*(n*B 3^3)-M B A^2)) =
      l^2*(l*(n*A 3^3*(n*B 3^3))-n*A 3^2*B 3*(l*M B A))^2-
      4*l*(n*A 3^3*(l*M B A)-l*(n*A 3^2*B 3)^2)*
        (l^2*(n*A 3^2*B 3*(n*B 3^3))-(l*M B A)^2) := by ring
  rw [h1] at h2
  linear_combination h2-l^4*e

#print axioms cubic_discriminant
#print axioms polar

end ThreeCubesResearch.ID.Radial.Plane
