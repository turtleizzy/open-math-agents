import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Fixed-ratio planes and monic binary cubics. The local constructions
and their scope are given in the companion note. -/

namespace ThreeCubesResearch.Dec27GE.Pair

variable {R : Type*} [CommRing R]

def f (r s u : R) := s^3-6*r*s*u^2+3*r*(r+1)*u^3

theorem total (s a b : R) :
    (s-b)^3+(s-a)^3+(a+b-s)^3 = s^3-6*a*b*s+3*a*b*(a+b) := by
  ring

theorem plane (r s u : R) :
    (s-u)^3+(s-r*u)^3+((1+r)*u-s)^3 = f r s u := by
  unfold f
  ring

theorem back (x y z r : R) (h : x+z = r*(y+z)) :
    f r (x+y+z) (y+z) = x^3+y^3+z^3 := by
  rw [← plane, add_mul, one_mul, ← h]
  ring

theorem squareClass (k s u a b : R) :
    (s-u*b^2)^3+(s-k*u*a^2)^3+(u*(k*a^2+b^2)-s)^3 =
      s^3-3*k*(u*a*b)^2*(2*s-u*(k*a^2+b^2)) := by
  ring

theorem discr (r : R) :
    -4*(-6*r)^3-27*(3*r*(r+1))^2 =
      -27*r^2*(9*r^2-14*r+9) := by
  ring

theorem scaled (r v u c : R) :
    f r (c*v) (c*u) = c^3*f r v u := by
  unfold f
  ring

def ordinary (n t : R) := n-(1-n*t)^3
def exceptional (N t : R) := 24*N-(1-N*t)^3
def linear (m t a : R) := a + 3*t - 3*m*t^2 + m^2*t^3

theorem mark (n t : R) :
    ordinary n t + (1-n*t)^3 = n ∧
    ordinary n t + 1 = n*linear n t 1 := by
  unfold ordinary linear
  constructor <;> ring

theorem mark_three (N t : R) :
    exceptional N t + (1-N*t)^3 = 8*(3*N) ∧
    exceptional N t + 1 = N*linear N t 24 := by
  unfold exceptional linear
  constructor <;> ring

def g (A B C v u : R) := A*v^3 - B*v*u^2 + C*u^3

theorem norm_ordinary (n t v u : R) :
    let r := ordinary n t
    f r (n*v) u = n*g (n^2) (6*r) (3*r*linear n t 1) v u := by
  dsimp only [f, g]
  rw [(mark n t).2]
  ring

theorem norm_nine (N t v u : R) :
    let r := ordinary (9*N) t
    f r (3*N*v) u = 9*N*g (3*N^2) (2*r) (3*r*linear (9*N) t 1) v u := by
  dsimp only [f, g]
  rw [(mark (9*N) t).2]
  ring

theorem norm_three (N t v u : R) :
    let r := exceptional N t
    f r (3*N*v) u = 3*N*g ((3*N)^2) (6*r) (r*linear N t 24) v u := by
  dsimp only [f, g]
  rw [(mark_three N t).2]
  ring

theorem solve (n r c A B C v u : ℤ)
    (hf : f r (c*v) u = n*g A B C v u) (h : g A B C v u = 1) :
    ∃ x y z : ℤ, x+z = r*(y+z) ∧ x^3+y^3+z^3=n := by
  refine ⟨c*v-u, c*v-r*u, (1+r)*u-c*v, by ring, ?_⟩
  rw [plane, hf, h, mul_one]

theorem exact_family (u : R) :
    let n := 3*u^2*(2-u)-1
    f (n-1) n u = n := by
  dsimp only [f]
  ring

#print axioms total
#print axioms plane
#print axioms back
#print axioms squareClass
#print axioms discr
#print axioms scaled
#print axioms mark
#print axioms mark_three
#print axioms norm_ordinary
#print axioms norm_nine
#print axioms norm_three
#print axioms solve
#print axioms exact_family

end ThreeCubesResearch.Dec27GE.Pair
