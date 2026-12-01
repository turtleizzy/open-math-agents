import Mathlib

namespace A399669.TupleSieve
open Finset

/-- Points below N whose distance to every selected offset is prime. -/
def primeTuples (T : Finset ℕ) (N : ℕ) :=
  (range N).filter fun n => ∀t∈T,(Nat.dist n t).Prime

end A399669.TupleSieve
