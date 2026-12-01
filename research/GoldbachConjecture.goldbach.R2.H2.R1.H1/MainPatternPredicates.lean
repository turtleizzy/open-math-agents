import MainPatternRows

/-! Arithmetic conditions for one interval of cutoffs and one set of small common prime factors. -/
namespace OMA.GoldbachMainTerm
open Finset

def patternWeight (L d : ℕ) : ℤ :=
  if d ≤ L then (patternRow d).1 else min (patternRow d).1 0

def patternOwner (d : ℕ) := (patternRow d).2.1

def patternBase (L U b : ℕ) : ℤ :=
  ∑ d ∈ Icc 1 U, if d.Coprime b then patternWeight L d else 0

def patternColumn (L U b p : ℕ) : ℤ := primeColumn (patternWeight L) patternOwner b U p

def patternColumnsOK (L U b : ℕ) (M : ℤ) : Bool :=
  (List.range (U+1)).all (fun p => if 17 ≤ p ∧ (patternRow p).2.2 = true then
    decide (patternColumn L U b p ≤ M) else true)

def RegionOK (L U b K : ℕ) (M : ℤ) : Prop :=
  0 ≤ M ∧
  ((U+1)^8 ≤ (b*17*19^K)^3 ∨ 100000000 < b*17*19^K) ∧
  160000 + K*M < patternBase L U b ∧ patternColumnsOK L U b M = true

instance (L U b K : ℕ) (M : ℤ) : Decidable (RegionOK L U b K M) := by
  unfold RegionOK
  infer_instance

end OMA.GoldbachMainTerm
