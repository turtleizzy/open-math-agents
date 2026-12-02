module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.CyclotomicCubicLocal

/-- Remaining discrete valuations when one of the two normalized coefficients has order one. -/
public theorem unit_valuation_cases (a j h : ℤ)
    (neg : 1+a+2*j < 0 → h=1+a+2*j)
    (pos : 0 < 1+a+2*j → h=0)
    (zero : 1+a+2*j=0 → 0≤h)
    (b : 1≤3+a+3*j) (c : 1≤3*h-a)
    (small : 3+a+3*j=1 ∨ 3*h-a=1) :
    (j= -1 ∧ a=1 ∧ 1≤h) ∨
    (a= -1 ∧ 0<j ∧ h=0) ∨
    (a= -1-3*j ∧ 0<j ∧ h= -j) ∨
    (j=0 ∧ a= -1 ∧ h=0) := by omega

/-- The exact identity controlling the discriminant in the double-root case. -/
public theorem critical_discriminant {K : Type*} [CommRing K] (a u : K) :
    4+a*(-a*u^3-3*u)^2=(a*u^2+1)^2*(a*u^2+4) := by ring

public abbrev F := ZMod 3

/-- Multiplication in F₃[π]/(π⁴) in the basis 1, π, π², π³. -/
@[expose] public def mul (a b : Fin 4 → F) : Fin 4 → F := fun i =>
  ∑ k ∈ Finset.range (i.val+1), a ⟨k%4, Nat.mod_lt _ (by decide)⟩ *
    b ⟨(i.val-k)%4,Nat.mod_lt _ (by decide)⟩

/-- An equality of truncated polynomials that cannot hold for either sign. -/
public theorem no_truncated_root (e : F) (y : Fin 4 → F) :
    ¬ ∀ i : Fin 4, mul (mul y y) y i -
      (if i.val < 2 then (0 : F) else e * (mul y y ⟨i.val - 2, by omega⟩)) =
      (if i.val=0 ∨ i.val=2 ∨ i.val=3 then -1 else 0) := by
  revert e y
  decide +kernel

#print axioms unit_valuation_cases
#print axioms critical_discriminant
#print axioms no_truncated_root

end ThreeCubesResearch.CyclotomicCubicLocal
