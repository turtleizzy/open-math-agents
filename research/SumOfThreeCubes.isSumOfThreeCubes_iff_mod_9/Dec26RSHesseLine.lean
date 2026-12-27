import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A rational conic of split Hessian planes through (1,1,-1). -/

namespace ThreeCubesResearch.RaySufficiency.HesseLine

variable {R : Type*} [CommRing R]

def A (u v : R) := u*v
def B (u v : R) := -(u-3*v)*(3*u-v)
def m (u v : R) := 3*u^2-2*u*v+3*v^2
def F (u v k l : R) := l^3+A u v*k*((m u v*k+3*l)^2+3*l^2)

theorem relation (u v : R) : m u v=8*A u v-B u v := by
  unfold m A B
  ring

theorem diagonal (u v k l : R) :
    m u v*F u v k l=A u v*(m u v*k+2*l)^3-B u v*l^3 := by
  unfold F
  linear_combination l^3*relation u v

theorem level (u v k l : R) :
    (k*(v*(u+v))+l)^3+(k*(u*(u+v))+l)^3+(-k*(u-v)^2-l)^3=F u v k l := by
  unfold F A m
  ring

theorem plane {u v k l x y z : R} (hx : x=k*(v*(u+v))+l)
    (hy : y=k*(u*(u+v))+l) (hz : z= -k*(u-v)^2-l) :
    x+z=k*u*(3*v-u) ∧ y+z=k*v*(3*u-v) ∧
    (x+y+2*z)^2+8*(x-y)^2=(m u v*k)^2 := by
  rw [hx, hy, hz]
  unfold m
  exact ⟨by ring, by ring, by ring⟩

theorem norm (u v k l : R) :
    let t := A u v*k
    let M := m u v*k+3*l
    (M+2*t-3*l)^2-36*t^2=(3*k*(u^2-v^2))^2 := by
  dsimp only [A,m]
  ring

end ThreeCubesResearch.RaySufficiency.HesseLine
