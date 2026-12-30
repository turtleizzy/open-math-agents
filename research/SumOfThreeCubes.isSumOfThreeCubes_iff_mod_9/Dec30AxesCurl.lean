import Mathlib.Tactic

/-! A finite planar separation argument by a signed edge count. -/
namespace ThreeCubesResearch.Axes

/-- Only edges between the starting region and the north region contribute. -/
inductive Color
  | start
  | north
  | east
  deriving DecidableEq

open Color Finset

def edge : Color → Color → ℤ
  | start,north => 1
  | north,start => -1
  | _,_ => 0

def mark : Color → ℤ
  | north => 1
  | _ => 0

theorem no_start {a b : Color} (x : a≠start) (y : b≠start) : edge a b=0 := by
  cases a <;> cases b <;> simp_all [edge]

theorem no_north {a b : Color} (x : a≠north) (y : b≠north) : edge a b=0 := by
  cases a <;> cases b <;> simp_all [edge]

theorem no_east {a b : Color} (x : a≠east) (y : b≠east) :
    edge a b=mark b-mark a := by
  cases a <;> cases b <;> simp_all [edge,mark]

theorem no_three : ∀ a b c : Color,
    ((a=start ∨ b=start ∨ c=start) → (a=north ∨ b=north ∨ c=north) →
      (a=east ∨ b=east ∨ c=east) → False) →
      edge a b+edge b c=edge a c := by
  intro a b c
  cases a <;> cases b <;> cases c <;> decide

/-- Summation of a closed discrete one-form around a rectangle. -/
theorem around (u v : ℕ → ℕ → ℤ) (curl : ∀ i j, u i j+v (i+1) j=v i j+u i (j+1))
    (m n : ℕ) :
    (∑ i ∈ range m, u i 0)+(∑ j ∈ range n, v m j) =
      (∑ j ∈ range n, v 0 j)+(∑ i ∈ range m, u i n) := by
  have step (i : ℕ) : u i 0+(∑ j ∈ range n, v (i+1) j) =
      (∑ j ∈ range n, v i j)+u i n := by
    induction n with
    | zero => simp
    | succ n h =>
      rw [sum_range_succ,sum_range_succ]
      linear_combination h+curl i n
  induction m with
  | zero => simp
  | succ m h =>
    rw [sum_range_succ,sum_range_succ (fun i => u i n)]
    linear_combination h+step m

#print axioms no_three
#print axioms around

end ThreeCubesResearch.Axes
