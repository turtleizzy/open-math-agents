import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Multiplication constants for a cubic algebra with a marked basis 1,u,v.
In the shifted basis U = u - h, V = v - g the mixed product is bc.
X,Y,D are the coordinates of u³ + v³ (D is the constant term).
-/

namespace ThreeCubesResearch.CubicOrder

structure Table where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  g : ℤ
  h : ℤ

namespace Table

variable (t : Table)

def X := t.a^2+3*t.a*t.h+3*t.h^2-t.b*t.d+t.c*(t.d+3*t.g)
def Y := t.d^2+3*t.d*t.g+3*t.g^2-t.a*t.c+t.b*(t.a+3*t.h)
def D := t.h^3+t.g^3-t.b*t.d*(t.a+3*t.h)-t.a*t.c*(t.d+3*t.g)+t.b*t.c*(t.b+t.c)

def A := t.d+t.h+t.g-t.c
def C := t.a+t.h+t.g-t.b
def P := t.a+t.d+3*t.h
def Q := t.a+t.d+3*t.g
def e := t.d-t.a-3*t.h-t.c-2*t.b
def f := -t.b-t.c-t.g-t.h
def L := t.A^2+t.A*t.C+t.C^2
def H := t.A^2*t.b+t.A*t.C*(t.g+t.h)+t.C^2*t.c
def N := t.e^2-3*t.e*t.f+3*t.f^2

def Good : Prop := t.X=0 ∧ t.Y=0

theorem consistency : t.C*t.P-t.A*t.Q=t.X-t.Y := by
  unfold A C P Q X Y
  ring

theorem norm_relation :
    t.N=t.L-t.A*t.P-t.C*t.P-t.C*t.Q+2*t.X+t.Y := by
  unfold N L A C P Q X Y e f
  ring

theorem constant_relation :
    t.D=(t.A-t.P)*(t.A*t.b+t.C*(t.g+t.h))+(t.C-t.Q)*(t.C*t.c)+(t.g+t.h)*t.X := by
  unfold A C P Q D X
  ring

theorem sum_relation :
    3*t.H=(t.C^2-t.A^2)*t.e+(t.A^2-2*t.A*t.C-2*t.C^2)*t.f+(t.C-t.A)*(t.X-t.Y) := by
  unfold H A C X Y e f
  ring

theorem regular (hd : t.D≠0) (ht : t.Good) : 0<t.L := by
  have e : 4*t.L=(2*t.A+t.C)^2+3*t.C^2 := by unfold L; ring
  by_contra! h
  have c : t.C=0 := by nlinarith [sq_nonneg (2*t.A+t.C),sq_nonneg t.C]
  rw [c] at e
  have a : t.A=0 := by nlinarith [sq_nonneg t.A]
  apply hd
  rw [t.constant_relation,a,c,ht.1]
  ring

theorem product (ht : t.Good) : t.L*t.D=t.H*t.N := by
  have c := t.consistency
  rw [ht.1,ht.2] at c
  rw [t.constant_relation,t.norm_relation,ht.1,ht.2]
  unfold H L
  linear_combination
    ((t.A+t.C)*(t.C*t.c)-t.C*(t.A*t.b+t.C*(t.g+t.h)))*c

/-- The pair is (p/(3L),q/(3L)). -/
def p := -(t.A^2*t.e-2*t.A*t.C*t.e+6*t.A*t.C*t.f-2*t.C^2*t.e+3*t.C^2*t.f)
def q := -(2*t.A^2*t.e-3*t.A^2*t.f+2*t.A*t.C*t.e-t.C^2*t.e+3*t.C^2*t.f)

theorem pair_sum (ht : t.Good) : t.p+t.q=9*t.H := by
  have s := t.sum_relation
  rw [ht.1,ht.2] at s
  unfold p q
  linear_combination -3*s

theorem pair_norm : t.p^2-t.p*t.q+t.q^2=3*t.L^2*t.N := by
  unfold p q L N
  ring

theorem pair_cube (ht : t.Good) : t.p^3+t.q^3=t.D*(3*t.L)^3 := by
  calc
    _ = (t.p+t.q)*(t.p^2-t.p*t.q+t.q^2) := by ring
    _ = _ := by rw [t.pair_sum ht,t.pair_norm]; linear_combination -27*t.L^2*t.product ht

end Table
end ThreeCubesResearch.CubicOrder
