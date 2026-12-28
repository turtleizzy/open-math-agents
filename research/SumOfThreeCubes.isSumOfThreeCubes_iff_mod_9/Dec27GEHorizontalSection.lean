import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The explicit 27 sections on the elliptic surface attached to horizontal tangency. -/
namespace ThreeCubesResearch.Dec27GE.Horizontal
variable {K : Type*} [Field K] [CharZero K]

def V (r q : K) := r*(q-1)*(q+8)^2-27*q^3
def rad1 (r : K) := 16*r
def rad2 (r : K) := -32*r^2
def rad3 (r : K) := 8*r*(r-2)

def L1 (q : K) := 1+q/2
def M1 (q : K) := 1+q/8
def L2 (q : K) := 1-5*q/8
def M2 (q : K) := 1-q
def L3 (r q : K) := 1+q*(r-6)/(8*r)
def M3 (r q : K) := 1-q*(r+3)/(4*r)

def W (u v L M : K) := L*u-M*v
def offset (r q d : K) := 3*q*d^2/(64*r^2)
def X (r q u v L M : K) := W u v L M + offset r q (u*v)
def R (r q U V L M : K) := 8*r*(L*M-9*q^2*U*V/(4096*r^4))
def Y (r q u v L M : K) :=
  R r q (u^3) (v^3) L M - 3*u*v*q/(4*r)*W u v L M

theorem collinear (r q u v L M : K) :
    Y r q u v L M =
      R r q (u^3) (v^3) L M - 3*(u*v)*q/(4*r)*
        (X r q u v L M-offset r q (u*v)) := by
  unfold X Y
  ring

theorem reduction (r q u v L M : K) (hr : r ≠ 0) :
    Y r q u v L M ^2 - 4*q*X r q u v L M ^3 =
      R r q (u^3) (v^3) L M ^2 -
        4*q*(L^3*u^3-M^3*v^3+27*q^3*(u^3*v^3)^2/(64*r^2)^3) := by
  unfold X Y W R offset
  field_simp
  ring

theorem first (r q u v : K) (hr : r ≠ 0)
    (hu : u^3=rad1 r) (hv : v^3=rad2 r) :
    Y r q u v (L1 q) (M1 q) ^2 - 4*q*X r q u v (L1 q) (M1 q) ^3 =
      -(r-q)*V r q := by
  rw [reduction r q u v _ _ hr,hu,hv]
  unfold R V L1 M1 rad1 rad2
  field_simp
  ring

theorem second (r q u v : K) (hr : r ≠ 0)
    (hu : u^3=rad2 r) (hv : v^3=rad3 r) :
    Y r q u v (L2 q) (M2 q) ^2 - 4*q*X r q u v (L2 q) (M2 q) ^3 =
      -(r-q)*V r q := by
  rw [reduction r q u v _ _ hr,hu,hv]
  unfold R V L2 M2 rad2 rad3
  field_simp
  ring

theorem third (r q u v : K) (hr : r ≠ 0)
    (hu : u^3=rad3 r) (hv : v^3=rad1 r) :
    Y r q u v (L3 r q) (M3 r q) ^2 - 4*q*X r q u v (L3 r q) (M3 r q) ^3 =
      -(r-q)*V r q := by
  rw [reduction r q u v _ _ hr,hu,hv]
  unfold R V L3 M3 rad3 rad1
  field_simp
  ring

theorem weierstrass (r q x y : K)
    (h : y^2-4*q*x^3= -(r-q)*V r q) :
    (q*y/2)^2=(q*x)^3-q^2*(r-q)*V r q/4 := by
  linear_combination (q^2/4)*h

end ThreeCubesResearch.Dec27GE.Horizontal

#print axioms ThreeCubesResearch.Dec27GE.Horizontal.collinear
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.reduction
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.first
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.second
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.third
#print axioms ThreeCubesResearch.Dec27GE.Horizontal.weierstrass
