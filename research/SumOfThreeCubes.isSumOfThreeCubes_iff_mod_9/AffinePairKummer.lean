import Mathlib.Tactic

/-! Exact identities for the degree-three part of the affine pair-sum
classification. The variables w,v are the rational and remaining roots
of the normalized intercept quartic. -/
namespace ThreeCubesResearch.AffinePairKummer

variable {R : Type*} [CommRing R]

def cubic (w v : R) :=
  (w+1)*v^3 + (w+1)*(w+4)*v^2 + (w+1)*w*(w+4)*v + w^2*(w+4)
def resolvent (w v : R) := v^2+(2*w+4)*v+w*(w+4)

theorem quartic_factor (w v : R) :
    (w+1)*(v^4+4*v^3)-w^3*(w+4)*(v+1)=(v-w)*cubic w v := by
  dsimp [cubic]; ring

theorem resolvent_cube (w v : R) (hv : cubic w v=0) :
    (w+1)^2*(resolvent w v)^3=w^3*(w+4)*(w^3*(w+4)-16*(w+1)) := by
  dsimp [resolvent]
  dsimp [cubic] at hv
  linear_combination
    (v^3*w+v^3+5*v^2*w^2+13*v^2*w+8*v^2+9*v*w^3+37*v*w^2+
      44*v*w+16*v+6*w^4+33*w^3+56*w^2+32*w)*hv

theorem kummer_factor (w : R) :
    w^3*(w+4)-16*(w+1)=(w-2)*(w+2)^3 := by ring

theorem ordinate_square (w v : R) (hv : cubic w v=0) :
    (v-w)^2*(v+4)*(w+4)+3*w*v*(v+w+4)^2=0 := by
  dsimp [cubic] at hv
  linear_combination 4*hv

theorem constant_collinearity (w v : R) (hv : cubic w v=0) :
    (v-w+v+w+4)*w^2*(w+2)*(w+4)+
    2*(w+1)*resolvent w v*v*(v+w+4)=0 := by
  dsimp [resolvent]
  dsimp [cubic] at hv
  linear_combination 2*(v+2*w+4)*hv

theorem leading_collinearity (w v : R) (hv : cubic w v=0) :
    -81*(w+1)*v^2*(v+w+4)*(w+2)+27*(w+1)*resolvent w v*(v-w)*(w+4)
      -27*(w+1)*w*(w+2)*(w+4)*(v-w)=0 := by
  dsimp [resolvent]
  dsimp [cubic] at hv
  linear_combination -54*(w+1)*hv

#print axioms quartic_factor
#print axioms resolvent_cube
#print axioms kummer_factor
#print axioms ordinate_square
#print axioms constant_collinearity
#print axioms leading_collinearity
end ThreeCubesResearch.AffinePairKummer
