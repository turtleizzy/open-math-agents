import Dec28CubeLift

/-! Choosing compatible small classes for a binary cubic residual. -/
namespace ThreeCubesResearch.CubeFactor

def Good9 (r : ZMod 9) : Prop := r=0 ∨ r=1 ∨ r=2 ∨ r=7 ∨ r=8

def Good7 (r : ZMod 7) : Prop := r≠3 ∧ r≠4

instance (r : ZMod 9) : Decidable (Good9 r) := by unfold Good9; infer_instance
instance (r : ZMod 7) : Decidable (Good7 r) := by unfold Good7; infer_instance

def AtNine (n m : ZMod 9) : Prop :=
  (∃ v : ZMod 9, n*m=3*v) ∧ ∀ v : ZMod 9, n*m=3*v → Good9 (n-(v*1*5)^3)

def AtSeven (n m : ZMod 7) : Prop :=
  let w := 27*n^2*m^3*2^3
  1-w ≠ 0 ∧ ∀ v : ZMod 7, n*m=3*v → ∀ r : ZMod 7,
    n=(v*2*(2*w^2))^3+(1-w)^3*r → Good7 r

set_option maxHeartbeats 1200000 in
theorem choose9 : ∀ n : ZMod 9, n≠4 → n≠5 → ∃ m : ZMod 9, AtNine n m := by
  unfold AtNine
  decide

set_option maxHeartbeats 1200000 in
theorem choose7 : ∀ n : ZMod 7, ∃ m : ZMod 7, AtSeven n m := by
  unfold AtSeven
  decide

end ThreeCubesResearch.CubeFactor
