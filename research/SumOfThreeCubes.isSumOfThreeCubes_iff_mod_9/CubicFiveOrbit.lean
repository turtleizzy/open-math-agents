module

public import CubicFiveCountsCore

namespace ThreeCubesResearch.CubicFiveCounts

/-- Multiply by expanding the base-five coefficients of the second factor.
The individual shifts use the sparse monic relation of the field. -/
@[expose] public def timesLoop (d : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | i+1, x, y, acc => timesLoop d i (step d x) (y/5) (linear d (y%5) acc x)

@[expose] public def mul (d x y : Nat) := timesLoop d d x y 0

@[expose] public def powBits (d : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | i+1, x, n, acc =>
      powBits d i (mul d x x) (n/2) (if n%2=1 then mul d acc x else acc)

@[expose] public def power (d n : Nat) := powBits d 16 5 n 1

public theorem primitive2 :
    power 2 24=1 ∧ power 2 (24/2)≠1 ∧ power 2 (24/3)≠1 := by decide +kernel

public theorem primitive4 :
    power 4 624=1 ∧ power 4 (624/2)≠1 ∧ power 4 (624/3)≠1 ∧
    power 4 (624/13)≠1 := by decide +kernel

public theorem primitive6 :
    power 6 15624=1 ∧ power 6 (15624/2)≠1 ∧ power 6 (15624/3)≠1 ∧
    power 6 (15624/7)≠1 ∧ power 6 (15624/31)≠1 := by decide +kernel

public theorem weights_at_zero :
    weight weights2 0=3 ∧ weight weights4 0=3 ∧ weight weights6 0=3 := by
  decide +kernel

#print axioms primitive2
#print axioms primitive4
#print axioms primitive6
#print axioms weights_at_zero

end ThreeCubesResearch.CubicFiveCounts
