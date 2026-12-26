import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

/-! A rational family for the prescribed pair norm.
The multiplier can first vary independently of the chosen level. -/
namespace ThreeCubesResearch.SexticPair

def K (g h : ℚ) := g^2+3*h^2/4
def coeff (n u a g h : ℚ) := n*K g h^2-u^3*g-u*h*a
def Z (n u a g h : ℚ) := -(a^2+3*u^4/4+6*n*u*g*K g h)/3
def S (n u a g h : ℚ) :=
  -a^2*u^2+3*a*h*n*u*K g h-2*n^2*K g h^3-5*g^3*n*u^3+9*g*h^2*n*u^3/4+u^6/4
def D (n u a g h : ℚ) :=
  2*a^3/9+2*a*n*g*u*K g h-a*u^4/2+9*g^2*h*n*u^3/2+3*h^3*n*u^3/8

variable {n u a g h P w : ℚ}

set_option maxHeartbeats 1200000 in
theorem identity (n u a g h : ℚ) :
    S n u a g h^2+3*D n u a g h^2 =
      4*(n*coeff n u a g h^3-Z n u a g h^3) := by
  unfold S D coeff Z K
  ring

/-- The coefficient determines the pair sum sought. The other
coordinate of this family is normalized by the same square. -/
theorem level (hp : coeff n u a g h=P) (hp0 : P≠0) (hw : w≠0) :
    let s := S n u a g h/(P^2*w)
    let b := D n u a g h/(P^2*w)
    let z := Z n u a g h/P
    let x := (s+b)/2
    let y := (s-b)/2
    z^3+P*w^2*(x^2-x*y+y^2)=n := by
  dsimp only
  have he := identity n u a g h
  rw [hp] at he
  field_simp
  linear_combination he

theorem exact_of_cube (hp : coeff n u a g h=P) (hp0 : P≠0) (hw : w≠0)
    (hs : S n u a g h=(P*w)^3) :
    let b := D n u a g h/(P^2*w)
    let z := Z n u a g h/P
    let x := (P*w^2+b)/2
    let y := (P*w^2-b)/2
    x^3+y^3+z^3=n := by
  have he := level hp hp0 hw
  dsimp only at he ⊢
  rw [hs,show (P*w)^3/(P^2*w)=P*w^2 by field_simp] at he
  linear_combination he

#print axioms identity
#print axioms exact_of_cube
end ThreeCubesResearch.SexticPair
