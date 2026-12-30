import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Polynomial core of the integral approximation construction in Dec29FXFixedOne.md. -/
namespace ThreeCubesResearch.FX.FixedOne
section
variable {R : Type*} [CommRing R]

def q (x y : R) := x^2-x*y+y^2

def base (u v w k : R) := u^3+v^3-3*u^2*v+3*(u-v)*w+3*k

def pole (u v w k : R) := k*(u+v)-q (u*v) w

def edgeX (u v w k : R) := (pole u v w k+k*u)*(u*v)-k*(u-v)*w-2*k^2
def edgeY (u v w k : R) := (pole u v w k+k*v)*w+k*(u-v)*(u*v)-k^2

set_option maxHeartbeats 3500000 in
theorem main_identity (u v w k : R) :
    base u v w k*k^3 = pole u v w k^3 + q (edgeX u v w k) (edgeY u v w k) := by
  unfold edgeX edgeY pole q base
  ring

theorem scaled_q (k a b x y : R) :
    q (k*(a*x-(a-b)*y)) (k*((a-b)*x+b*y)) = k^2*q a b*q x y := by
  unfold q
  ring

theorem global_row [IsDomain R] {u v w k h n z a b x y : R} (hk : k ≠ 0)
    (he : q a b = h*k) (hn : base u v w k = n) (hz : pole u v w k = k*z)
    (hx : edgeX u v w k = k*(a*x-(a-b)*y))
    (hy : edgeY u v w k = k*((a-b)*x+b*y)) :
    n = z^3 + h*q x y := by
  have m := main_identity u v w k
  rw [hn,hz,hx,hy,scaled_q,he] at m
  apply mul_right_cancel₀ (pow_ne_zero 3 hk)
  linear_combination m

/-- Exact local section, stated with denominators cleared. -/
theorem seed (h z x y : R) {a b k : R} (ha : 3*a = -h*(2*x-y))
    (hb : 3*b = -h*(x+y)) (hk : 3*k = h*q x y) :
    9*q a b = 9*(h*k) ∧ base z 0 0 k = z^3+h*q x y ∧ pole z 0 0 k = k*z ∧
    3*edgeX z 0 0 k = 3*(k*(a*x-(a-b)*y)) ∧
    3*edgeY z 0 0 k = 3*(k*((a-b)*x+b*y)) := by
  unfold edgeX edgeY pole base q
  unfold q at hk
  refine ⟨?_,?_,by ring,?_,?_⟩
  · rw [show 9*(a^2-a*b+b^2) = (3*a)^2-(3*a)*(3*b)+(3*b)^2 by ring, ha, hb]
    linear_combination -3*h*hk
  · linear_combination hk
  · linear_combination -k*(x-y)*ha-k*y*hb-2*k*hk
  · linear_combination -k*x*ha-k*(y-x)*hb-k*hk

theorem seed_input (h x y : R) {a b : R} (ha : 3*a = -h*(2*x-y))
    (hb : 3*b = -h*(x+y)) :
    9*q a b = 3*h^2*q x y := by
  unfold q
  rw [show 9*(a^2-a*b+b^2) = (3*a)^2-(3*a)*(3*b)+(3*b)^2 by ring, ha, hb]
  ring

/-- If the face is a multiple of k, then the edge is a multiple of k². -/
theorem integral_face {k u v w r s : R} (hr : u*v = k*r) (hs : w = k*s) :
    let z := u+v-k*q r s
    pole u v w k = k*z ∧
    edgeX u v w k = k^2*((z+u)*r-(u-v)*s-2) ∧
    edgeY u v w k = k^2*((z+v)*s+(u-v)*r-1) := by
  dsimp only
  unfold edgeX edgeY pole q
  rw [hr,hs]
  constructor
  · ring
  constructor <;> ring

/-- Integral formula for the final quotient when h is locally a unit. -/
theorem integral_edge {k a b c d h x y : R} (he : q a b = h*k)
    (hx : h*x = a*d+b*(c-d)) (hy : h*y = a*(d-c)+b*c) :
    h*(k*(a*x-(a-b)*y)) = h*(k^2*c) ∧
    h*(k*((a-b)*x+b*y)) = h*(k^2*d) := by
  unfold q at he
  constructor
  · linear_combination k*a*hx-k*(a-b)*hy+k*c*he
  · linear_combination k*(a-b)*hx+k*b*hy+k*d*he

def norm3 (D r s t : R) := r^3+D*s^3+D^2*t^3-3*D*r*s*t

theorem section_norm3 (d a : R) :
    norm3 (a^3) ((2+d)*a^2) ((d-1)*a) (d-1) = (3*a^2)^3*d := by
  unfold norm3
  ring

theorem d_remainder (D d v : R) :
    D-(v+d)^3-v^3+3*(v+d)^2*v = D+v^3+d*(3*v^2-d^2) := by ring

theorem pair (x y : R) : (x+y)*q x y = x^3+y^3 := by unfold q; ring
end

#print axioms main_identity
#print axioms global_row
#print axioms seed
#print axioms seed_input
#print axioms integral_face
#print axioms integral_edge
#print axioms section_norm3
#print axioms d_remainder
#print axioms pair
end ThreeCubesResearch.FX.FixedOne
