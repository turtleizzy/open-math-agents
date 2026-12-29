import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! An integral transfer from a split binary cubic, with three disjoint
representations of a family of levels equal to 3 modulo 9. -/

namespace ThreeCubesResearch.Dec26GCRotate

def X (a b t : ℤ) : ℤ := b + 3*(a+b)*t^3
def Y (a b t : ℤ) : ℤ := a - 3*(a+b)*t^3
def Z (a b c t : ℤ) : ℤ := c - 3*(a+b)*t^2

theorem transfer (a b c t : ℤ) (h : a-b=3*c*t) :
    (X a b t)^3+(Y a b t)^3+(Z a b c t)^3=c^3+a*b*(a+b) := by
  unfold X Y Z
  linear_combination (a+b)*(a-b+3*c*t-9*(a+b)*t^3)*h

theorem split_thue (a b c t : ℤ) (h : a-b=3*c*t) :
    4*((X a b t)^3+(Y a b t)^3+(Z a b c t)^3) =
      (a+b)^3-9*(a+b)*c^2*t^2+4*c^3 := by
  rw [transfer a b c t h]
  linear_combination -(a+b)*(a-b+3*c*t)*h

def level (u v : ℤ) : ℤ := 1+(1+3*u)*(1+3*v)*(2+3*u+3*v)

theorem hard (u v : ℤ) : 9 ∣ level u v - 3 := by
  exact ⟨u+v+u^2+4*u*v+v^2+3*u^2*v+3*u*v^2, by unfold level; ring⟩

theorem three (u v : ℤ) :
    let a := 1+3*u
    let b := 1+3*v
    let c := -a-b
    let t := u-v
    let r := 1+u+2*v
    let s := -1-2*u-v
    (X a b t)^3+(Y a b t)^3+(Z a b 1 t)^3 = level u v ∧
    (X b c r)^3+(Y b c r)^3+(Z b c 1 r)^3 = level u v ∧
    (X c a s)^3+(Y c a s)^3+(Z c a 1 s)^3 = level u v := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals
    rw [transfer _ _ _ _ (by ring)]
    unfold level
    ring

set_option maxHeartbeats 1800000 in
/-- The parameter cone is u ≥ 100 + 100q and v = 2u + q with q ≥ 0.
The displayed inequalities distinguish all nine coordinates. -/
theorem disjoint (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let u := 100+p+100*q
    let v := 2*u+q
    let a := 1+3*u
    let b := 1+3*v
    let c := -a-b
    let t := u-v
    let r := 1+u+2*v
    let s := -1-2*u-v
    Y c a s < X b c r ∧ X b c r < X a b t ∧ X a b t < Z a b 1 t ∧
    Z a b 1 t < Z b c 1 r ∧ Z b c 1 r < Z c a 1 s ∧
    Z c a 1 s < Y a b t ∧ Y a b t < Y b c r ∧ Y b c r < X c a s := by
  dsimp only [X, Y, Z]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [← sub_pos]
    ring_nf
    positivity

end ThreeCubesResearch.Dec26GCRotate

#print axioms ThreeCubesResearch.Dec26GCRotate.transfer
#print axioms ThreeCubesResearch.Dec26GCRotate.split_thue
#print axioms ThreeCubesResearch.Dec26GCRotate.hard
#print axioms ThreeCubesResearch.Dec26GCRotate.three
#print axioms ThreeCubesResearch.Dec26GCRotate.disjoint
