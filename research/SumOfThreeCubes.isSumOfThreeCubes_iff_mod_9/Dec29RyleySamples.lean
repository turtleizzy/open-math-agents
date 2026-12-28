import Dec29RyleyTwo
import Dec27IDScale

/-! Residues of the sextic section at two and three. -/
namespace ThreeCubesResearch.PairedNorm

namespace Samples

open ID.Sextic.Scale

local notation "SxP" => ID.Sextic.Scale.P
local notation "SxB" => ID.Sextic.Scale.B

def test (n w a b : ℤ) : Prop :=
  let k := (n + 2 - (w+1)^3)/3
  M 1 w k = n ∧ F 1 w k % 27 = 0 ∧ F 1 w k % 81 ≠ 0 ∧
    (SxP 1 w k - a*F 1 w k) % 243 = 0 ∧
    (SxB 1 w k - a*F 1 w k) % 243 = 0 ∧
    (C 1 w k - b*F 1 w k) % 243 = 0

theorem three : ∀ i : Fin 27,
    test (3 + 27*(i.val:ℤ)) 7 1 1 ∧
    test (12 + 27*(i.val:ℤ)) 1 4 7 ∧
    test (21 + 27*(i.val:ℤ)) 4 7 4 := by
  unfold test
  decide +kernel

theorem two :
    let k : ℚ := -13/3
    M 2 1 k = -1 ∧ 729*SxB 2 1 k = (Two.X 0:ℚ) ∧ 729*C 2 1 k = (Two.X 1:ℚ) ∧
    729*SxP 2 1 k = (Two.X 2:ℚ) ∧ 729*F 2 1 k = (Two.X 3:ℚ) := by
  rw [show Two.X 2 = 5349215 by decide, show Two.X 3 = 1040337 by decide]
  norm_num [Two.X,ID.Sextic.Scale.B,C,ID.Sextic.Scale.P,Q,L,F,E,R,H,M]

#print axioms three
#print axioms two

end Samples

end ThreeCubesResearch.PairedNorm
