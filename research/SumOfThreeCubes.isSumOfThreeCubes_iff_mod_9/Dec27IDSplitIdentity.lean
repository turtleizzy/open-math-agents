import Mathlib

/-! A point on a split cubic produces a sum of three cubes with a
quartic pair-sum denominator. There is also a second branch. -/
namespace ThreeCubesResearch.ID.SplitForm

variable {R : Type} [CommRing R]

def g (X Y : R) := (2*X-Y)*(X-2*Y)
def D (n X Y A E : R) := n*g X Y^2-72*A*(X-Y)*E^2+4*(X+Y)*E^3
def Z (n X Y A E : R) := 2*E*(18*A^2*E-n*(X+Y)*g X Y-2*E^3)
def H (n X Y A E : R) :=
  -n^2*g X Y^3+108*n*A*(X-Y)*g X Y*E^2
  -n*(8*g X Y+18*X*Y)*(X+Y)*E^3-864*A^2*E^4-8*E^6
def S (A E : R) := 108*A^2*E^2
def C (n X Y A E : R) := 2*A*(A^2+2*E^2)-n*X*Y*(Y-X)
def L (n X Y A E : R) :=
  4*A*n*(X+Y)*g X Y-3*E*n*X*Y*(X-Y)-186*A^3*E-4*A*E^3

set_option maxHeartbeats 2500000 in
theorem identity (n X Y A E : R) :
    n*D n X Y A E^3-Z n X Y A E^3-H n X Y A E^2-3*(324*A^3*E^3)^2 =
    972*E^5*C n X Y A E*L n X Y A E := by
  unfold D Z H C L g
  ring

theorem rotate (n X Y A E : R) :
    C n (-Y) (X-Y) A E=C n X Y A E ∧ L n (-Y) (X-Y) A E=L n X Y A E ∧
    Z n (-Y) (X-Y) A E=Z n X Y A E ∧
    H n (-Y) (X-Y) A E-H n X Y A E=
      3*n*(X^2-X*Y+Y^2)*(D n X Y A E-D n (-Y) (X-Y) A E) := by
  unfold C L Z H D g
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem three_sum (n X Y A E : R) :
    D n X Y A E+D n (-Y) (X-Y) A E+D n (Y-X) (-X) A E =
    9*n*(X^2-X*Y+Y^2)^2 := by
  unfold D g
  ring

theorem scaled (n X Y A E : R) (h : C n X Y A E=0 ∨ L n X Y A E=0) :
    4*n*D n X Y A E^3 = 4*Z n X Y A E^3 + S A E^3 + 4*H n X Y A E^2 := by
  have he := identity n X Y A E
  have hz : 972*E^5*C n X Y A E*L n X Y A E = 0 := by
    rcases h with h|h <;> rw [h] <;> ring
  rw [hz] at he
  unfold S
  linear_combination 4*he

#print axioms identity
#print axioms rotate
#print axioms three_sum
#print axioms scaled

end ThreeCubesResearch.ID.SplitForm
