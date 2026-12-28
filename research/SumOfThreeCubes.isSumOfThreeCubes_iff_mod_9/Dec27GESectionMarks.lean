import Dec27GESection

/-! Small local inputs to the varying-error section. -/
namespace ThreeCubesResearch.Dec27GE.Section

abbrev mark (p : ℕ) (n b h w : ℚ) : Prop :=
  let N := n*w^3
  let m := M N b h
  let a := A N b h / (324*m)
  let t := N*(b^2-h)/m
  let u := G N a b h t
  let d := (N-t^3)/u
  let q := X N a b h t d
  w ≠ 0 ∧ m ≠ 0 ∧ u ≠ 0 ∧
  ((d+q)/(2*w)).den % p ≠ 0 ∧ ((d-q)/(2*w)).den % p ≠ 0 ∧
  ((t+c a h*d)/w).den % p ≠ 0

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem mark2 :
    mark 2 1 0 1 5 ∧ mark 2 2 (1/2) 0 1 ∧ mark 2 4 (1/2) 0 (1/2) := by
  decide +kernel

theorem mark3unit :
    mark 3 1 (1/3) 0 (2/3) ∧ mark 3 2 (1/3) 0 1 ∧ mark 3 108 0 (-1/3) (1/3) := by
  decide +kernel

theorem mark3one :
    mark 3 3 (1/3) (-4/3) 1 ∧ mark 3 6 (1/3) (-1/3) (-1) ∧
      mark 3 12 (1/3) (2/3) 1 := by
  decide +kernel

theorem mark3two :
    mark 3 9 0 (-1/3) (1/3) ∧ mark 3 18 0 (-1/3) (1/3) ∧
      mark 3 36 0 (-1/3) (1/3) := by
  decide +kernel

#print axioms mark2
#print axioms mark3unit
#print axioms mark3one
#print axioms mark3two

end ThreeCubesResearch.Dec27GE.Section
