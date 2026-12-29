import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The conic and quartic rotation at square multiples of an integer. -/
namespace ThreeCubesResearch.RaySufficiency.SquareOrbit

section
variable {R : Type*} [CommRing R]

theorem factored (k M x y : R) :
    x^3+y^3+(M-x-y)^3-M*(M+k*(x+y))^2 =
    -(x+y)*(3*x*y+(k^2-3)*M*(x+y)+(2*k+3)*M^2) := by ring

theorem factors {k M x y : R} :
    (3*x+(k^2-3)*M)*(3*y+(k^2-3)*M)-k*(k^3-6*k-6)*M^2 =
    3*(3*x*y+(k^2-3)*M*(x+y)+(2*k+3)*M^2) := by ring

theorem equation (H D M a b : R) :
    4*(M-a*H)^3+H*(H^2+3*D^2)-4*M*(M+(b-a)*H)^2 =
    H*(3*D^2-(4*a^3-1)*H^2-4*M*((b-a)^2-3*a^2)*H-4*M^2*(2*b+a)) := by ring

theorem discriminant (M a b : R) :
    (2*M*((b-a)^2-3*a^2))^2-(4*a^3-1)*(4*M^2*(2*b+a)) =
    4*M^2*(b^4-4*a*b^3+a+2*b) := by ring

def G (A s t : R) := s^2-A*t^2
def J (A s t : R) := (G A s t)^2+8*A*s^2*t^2
def K (A s t : R) := 4*s*t*(s^2+A*t^2)
def change (A B H D s t : R) := 8*s^2*t^2*(A*H+B)+K A s t*D

theorem norm (A s t : R) : (J A s t)^2-A*(K A s t)^2=(G A s t)^4 := by
  unfold J G K
  ring

set_option maxHeartbeats 600000 in
theorem rotate {A B C H D : R} (s t : R)
    (he : D^2=A*H^2+2*B*H+C) :
    let H' := (G A s t)^2*H+change A B H D s t
    let D' := J A s t*D+K A s t*(A*H+B)
    D'^2=A*H'^2+2*B*H'*(G A s t)^2+C*(G A s t)^4 := by
  dsimp only [change,J,K,G]
  linear_combination (s^2-A*t^2)^4*he

theorem scale (M h d a b H r G : R)
    (hd : d=h*(M+(b-a)*H)) :
    G*(G^2*d+h*(b-a)*r)=G*h*(M*G^2+(b-a)*(G^2*H+r)) := by
  linear_combination G^3*hd

theorem localE {j m r s d H Z : R}
    (hr : r*H=m*j^2-3*Z) (hs : j*s*H=3*d-j*Z) :
    j*((4*r^3-27)*H+2*m*j^2*((3*s-r)^2-3*r^2)) =
      9*(-3*j*H+2*m*j^3*s^2-4*r*(r*d+j*Z*s)) := by
  linear_combination (4*j*r^2+12*j*r*s)*hr-12*r^2*hs

end

theorem seed {n k M x y u v c : ℤ}
    (hm : M=n*u^2*v^2)
    (hx : 3*x+(k^2-3)*M=c*k*u^4)
    (hy : c*(3*y+(k^2-3)*M)=n^2*(k^3-6*k-6)*v^4)
    (hc : c ≠ 0) :
    x^3+y^3+(M-x-y)^3=n*(u*v*(M+k*(x+y)))^2 := by
  have h : 3*x*y+(k^2-3)*M*(x+y)+(2*k+3)*M^2=0 := by
    apply mul_left_cancel₀ (show (3:ℤ)≠0 by decide)
    rw [← factors,hx]
    apply mul_left_cancel₀ hc
    rw [hm] at hy ⊢
    linear_combination c*k*u^4*hy
  have e := factored k M x y
  rw [h] at e
  linear_combination e+(M+k*(x+y))^2*hm

#print axioms rotate
#print axioms seed
#print axioms localE

end ThreeCubesResearch.RaySufficiency.SquareOrbit
