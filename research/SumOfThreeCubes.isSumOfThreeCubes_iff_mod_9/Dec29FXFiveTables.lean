import Dec29FXFiveOrbit

/-! The finite derivative and mod-three tables of Dec29FXRecFive.md. -/

namespace ThreeCubesResearch.FX.Rec.Five

set_option maxRecDepth 10000
set_option maxHeartbeats 500000

abbrev J := Point F5 × Point F5

def plus : J := (root,⟨0,1,4⟩)
def minus : J := (⟨-1,2,-4⟩,⟨0,1,-4⟩)
def run (j : ℕ) (a : J) := tangent (j-1) a.1 a.2
def label (a : J) (j : ℕ) := ((run j a).1.x,(run j a).2.x)

theorem minus_returns : run 66 minus = minus := by decide +kernel
theorem plus_returns : run 14 plus = plus := by decide +kernel

theorem minus_table : [7,3,5,9,19].map (label minus) =
    [(0,4),(1,3),(2,1),(3,3),(4,2)] := by decide +kernel

theorem plus_table : [6,2,8,5].map (label plus) =
    [(0,1),(1,1),(3,1),(4,4)] := by decide +kernel

def ref (N : F3) : Coef F3 × Point F3 := (⟨1,-N⟩,⟨N,N,0⟩)
def run₃ (N : F3) (k : ℕ) :=
  (fun t : Coef F3 × Point F3 => (t.1.next,t.1.step t.2))^[k] (ref N)

theorem three_table (N : F3) (h : N≠0) :
    run₃ N 24 = ref N ∧
    ((run₃ N 4).2.x,(run₃ N 4).2.y)=(-N,-1) ∧
    ((run₃ N 16).2.x,(run₃ N 16).2.y)=(N,1) := by
  have cases : ∀ a : F3, a=0 ∨ a=1 ∨ a= -1 := by decide
  rcases cases N with rfl|rfl|rfl
  · exact absurd rfl h
  · decide +kernel
  · decide +kernel

#print axioms minus_returns
#print axioms plus_returns
#print axioms minus_table
#print axioms plus_table
#print axioms three_table

end ThreeCubesResearch.FX.Rec.Five
