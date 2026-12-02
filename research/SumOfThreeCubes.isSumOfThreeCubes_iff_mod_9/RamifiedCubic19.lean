module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace ThreeCubesResearch.RamifiedCubic19

public theorem noncube_two (x : ZMod 19) : x^3 ≠ 2 := by
  revert x
  decide +kernel

/-- Expand the double cluster at its midpoint before reduction. -/
public theorem midpoint {K : Type*} [CommRing K] (a r δ ρ V : K) :
    a*(r+ρ*V)*((r+ρ*V)-(r+δ))*((r+ρ*V)-(r-δ)) =
    a*(r+ρ*V)*(ρ^2*V^2-δ^2) := by ring

public theorem simple_invariant {K : Type*} [Field K] {W V : K}
    (hV : V ≠ 0) (h : W^3=1-V^3) : (W/V)^3=1/V^3-1 := by
  field_simp [hV]
  linear_combination h

public theorem double_invariant {K : Type*} [Field K] {W V : K}
    (hV : V ≠ 0) (h : W^3=1-V^6) : (1/V^3)^2=(W/V^2)^3+1 := by
  field_simp [hV]
  linear_combination -h

public theorem triple_invariant {K : Type*} [Field K] {W V : K}
    (hV : V ≠ 0) (h : W^3=1-V^9) : (W/V^3)^3=1/V^9-1 := by
  field_simp [hV]
  linear_combination h

/-- Number of affine points over F₁₉. -/
@[expose] public def affine (D : Nat) : Nat :=
  ((List.range 19).flatMap fun x =>
    (List.range 19).filter fun y => y^2%19=(x^3+D)%19).length

public theorem point_counts : affine 1=11 ∧ affine 5=26 ∧ affine 4=20 := by decide +kernel

public theorem trace_extensions :
    (8:ℤ)^2-2*19=26 ∧ (-7:ℤ)^2-2*19=11 ∧
    (26:ℤ)≠11 ∧ (-26:ℤ)≠11 ∧ (8:ℤ)≠-7 ∧ (-8:ℤ)≠-7 := by decide

#print axioms noncube_two
#print axioms midpoint
#print axioms simple_invariant
#print axioms double_invariant
#print axioms triple_invariant
#print axioms point_counts
#print axioms trace_extensions

end ThreeCubesResearch.RamifiedCubic19
