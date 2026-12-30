import Mathlib

/-! A quadratic exchange and a sextic identity for displaced three-cube rows. -/
namespace ThreeCubesResearch.IX.Cross

set_option maxHeartbeats 1000000

def delta (v : ℤ) := 54*v - 3

def W (v m k : ℤ) :=
  19*((9*k-4)^2 - delta v * (3*m)^2) + 18*v^2 + 1512*v - 16

def level (v : ℤ) := 3*v*(72-v)^3

def x (v m k : ℤ) :=
  20577*m^3 + 684*m*(v+1) + v^2 + 306*v + 296 - 3249*k*m - 722*k

def z (v m k : ℤ) := 114*k - 1083*m^2 - 6*v - 25

def j (v k : ℤ) := 1444*k - 2*v^2 - 612*v - 591

def other (v m : ℤ) := 513*m^2 - 84 - v

theorem exchange (v m k : ℤ) : W (other v m) m k = W v m k := by
  unfold W delta other
  ring

theorem start : W 3758 3 185 = 0 := by
  norm_num [W, delta]

theorem identity (v m k : ℤ) :
    27 * (x v m k ^ 3 + (1-x v m k)^3 + z v m k ^ 3 - level v -
      3 * (1-x v m k + z v m k) * j v k) =
    -19 * (1584-1368*k+9747*m^2+216*v) * W v m k := by
  unfold W delta x z j level
  ring

theorem cubes (v m k : ℤ) (e : W v m k = 0) :
    x v m k ^ 3 + (1-x v m k)^3 + z v m k ^ 3 =
      level v + 3*(1-x v m k + z v m k)*j v k := by
  have h := identity v m k
  rw [e, mul_zero] at h
  omega

theorem row (v m k : ℤ) (e : W v m k = 0) :
    3*(1-x v m k + z v m k)*((z v m k+x v m k-1)^2-4*j v k) =
      4*(level v-x v m k ^ 3) - (1-x v m k + z v m k)^3 := by
  linear_combination 4 * cubes v m k e

theorem miss (v k : ℤ) : j v k % 2 = 1 := by
  unfold j
  omega

#print axioms exchange
#print axioms identity
#print axioms cubes
#print axioms row
#print axioms miss

end ThreeCubesResearch.IX.Cross
