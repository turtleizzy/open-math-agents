import Mathlib.Tactic

/-! Certificates that one Richmond factor has a simple zero away from the
other discriminant factors and every endpoint pair sum, outside a finite
list of primes. All polynomial certificates work over any commutative ring. -/
namespace ThreeCubesResearch.RichmondTangentRamification
variable {K : Type*} [CommRing K]
def a (t : K) := 2*t^3 + 6*t^2 - 3*t + 2
def a' (t : K) := 6*t^2 + 12*t - 3
def h (t : K) := t^2 - t + 1
def x (t : K) := t^3 + 1
def y (t : K) := -t^3 + 3*t - 1
def z (t : K) := -3*t^2 + 3*t
def v (t : K) := 9*t^7 - 27*t^6 + 54*t^5 - 63*t^4 + 54*t^3 - 27*t^2 + 9*t

theorem first_factor (t : K) : v t-2*(x t)^3= -(h t)^3*(a t) := by
  unfold v x h a
  ring

theorem transverse (t : K) (root : a t=0) : (-2*t^2 - 7*t + 1)*(a' t)=(27 : K) := by
  unfold a at root
  unfold a'
  linear_combination (-(6*t + 15))*root

theorem parameter (t : K) (root : a t=0) : (-2*t^2 - 6*t + 3)*(t)=(2 : K) := by
  unfold a at root
  linear_combination (-(1))*root

theorem nonzero_h (t : K) (root : a t=0) : (2*t^2 + 10*t + 11)*(h t)=(9 : K) := by
  unfold a at root
  unfold h
  linear_combination (-(-t - 1))*root

theorem first (t : K) (root : a t=0) : (-2*t^2 + 2*t + 31)*(x t)=(27 : K) := by
  unfold a at root
  unfold x
  linear_combination (-(t^2 - 4*t - 2))*root

theorem second (t : K) (root : a t=0) : (-22*t^2 - 74*t + 13)*(y t)=(57 : K) := by
  unfold a at root
  unfold y
  linear_combination (-(-11*t^2 - 4*t + 35))*root

theorem third (t : K) (root : a t=0) : (-10*t^2 - 26*t + 31)*(z t)=(42 : K) := by
  unfold a at root
  unfold z
  linear_combination (-(21 - 15*t))*root

theorem first_second (t : K) (root : a t=0) : (-2*t^2 - 6*t + 3)*(x t+y t)=(6 : K) := by
  unfold a at root
  unfold x y
  linear_combination (-(3))*root

theorem first_third (t : K) (root : a t=0) : (-42*t^2 - 94*t + 183)*(x t+z t)=(381 : K) := by
  unfold a at root
  unfold x z
  linear_combination (-(21*t^2 - 79*t + 99))*root

theorem second_third (t : K) (root : a t=0) : (-2*t^2 - 6*t + 3)*(y t+z t)=(9 : K) := by
  unfold a at root
  unfold y z
  linear_combination (-(-t^2 - 3*t + 6))*root

theorem second_factor (t : K) (root : a t=0) : (-14754*t^2 - 48642*t + 10967)*(v t-2*(y t)^3)=(148176 : K) := by
  unfold a at root
  unfold y v
  linear_combination (-(14754*t^8 + 4380*t^7 - 68369*t^6 - 176883*t^5 + 759042*t^4 - 462583*t^3 - 252540*t^2 + 192675*t + 63121))*root

theorem third_factor (t : K) (root : a t=0) : (34458*t^2 + 117210*t - 12955)*(v t-2*(z t)^3)=(370386 : K) := by
  unfold a at root
  unfold z v
  linear_combination (-(-155061*t^6 - 527445*t^5 + 1686438*t^4 - 896859*t^3 - 753786*t^2 + 336087*t + 185193))*root

theorem pair_cubes (t : K) (root : a t=0) : (11550*t^2 + 40542*t + 55)*((x t)^3+(y t)^3)=(71982 : K) := by
  unfold a at root
  unfold x y
  linear_combination (-(-51975*t^6 - 26514*t^5 + 157257*t^4 - 16200*t^3 - 209061*t^2 + 53739*t + 35991))*root
#print axioms first_factor
#print axioms transverse
#print axioms parameter
#print axioms nonzero_h
#print axioms first
#print axioms second
#print axioms third
#print axioms first_second
#print axioms first_third
#print axioms second_third
#print axioms second_factor
#print axioms third_factor
#print axioms pair_cubes
end ThreeCubesResearch.RichmondTangentRamification
