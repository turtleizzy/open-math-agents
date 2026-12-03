module

public import Mathlib.Algebra.Field.ZMod

/-! Finite witness for radial words restricted to one singular residual cubic. -/
namespace ThreeCubesResearch.FlexSwitchMixedContact

public abbrev K := ZMod 101
instance : Fact (Nat.Prime 101) := ⟨by decide⟩
public abbrev Triple := Fin 3 → K

/-- Addition on the specified affine short Weierstrass chart. Every slope
and final affine inverse is guarded, including the doubling chart. -/
public def addShort (P Q : K × K) : Option (K × K) := do
  let (num,den) := if P = Q then (3*P.1^2, 2*P.2) else (Q.2-P.2, Q.1-P.1)
  if den = 0 then none else
    let slope := num/den
    let x := slope^2-P.1-Q.1
    some (x, slope*(P.1-x)-P.2)

/-- Apply [4], or [3] if `triple` is true, through the radial plane at `i`.
The target level is 24 throughout. -/
public def move (P : Triple) (i : Fin 3) (triple : Bool) : Option Triple := do
  let j := i+1
  let k := i+2
  let s := P j + P k
  if s = 0 then none else
    let w := P j - P k
    let A : K × K := (12*24/s, 36*24*w/s)
    let B ← addShort A A
    let C ← if triple then addShort A B else addShort B B
    if C.1 = 0 then none else
      let t : K := 12*24/C.1
      let u := C.2*t/(36*24)
      some fun l => if l = i then P i*t/s else if l = j then (t+u)/2 else (t-u)/2

public def start : Triple := fun i => if i=0 then 3 else if i=1 then -1 else 75
public def prefixes : List (List (Fin 3)) := [[],[0],[1],[0,1],[1,0]]

/-- All fifteen word evaluations at the same algebraic starting point lift
from this good specialization as rational maps with nonzero denominators. -/
public def allDefined : Bool := prefixes.all fun word =>
  let hit := word.foldlM (fun P i => move P i false) start
  (List.finRange 3).all fun j => (hit.bind (fun P => move P j true)).isSome

public theorem level_and_root : (75:K)^3 = -2 ∧
    start 0 ^ 3 + start 1 ^ 3 + start 2 ^ 3 = 24 := by decide

public theorem defined_all : allDefined = true := by
  set_option maxRecDepth 100000 in decide +kernel

end ThreeCubesResearch.FlexSwitchMixedContact
