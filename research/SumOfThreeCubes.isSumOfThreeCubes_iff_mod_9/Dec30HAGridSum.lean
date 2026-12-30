import Dec30HAGridFlat

/-! Discrete integration on rectangular grids with shifted base point. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {S : Finset ℕ} {f : Data} {x y : Point} {v : Value}

def total (N : ℕ) : ℕ → Signal → Signal
  | 0 => fun h x => h x
  | n+1 => fun h x => ∑ a ∈ range N,total N n h (step x n a)

theorem total_zero (N n : ℕ) (x : Point) : total N n (fun _ => 0) x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [total,ih]

theorem total_sub (N n : ℕ) (h k : Signal) (x : Point) :
    total N n (fun u => h u-k u) x = total N n h x - total N n k x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [total,ih,sum_sub_distrib]

theorem total_sum (N n : ℕ) (h : ℕ → Signal) (S : Finset ℕ) (x : Point) :
    total N n (fun u => ∑ i ∈ S,h i u) x = ∑ i ∈ S,total N n (h i) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [total,ih]; exact sum_comm

theorem total_step (N n : ℕ) (h : Signal) (x : Point) (j b : ℕ) :
    total N n (fun u => h (step u j b)) x = total N n h (step x j b) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [total,ih]
    exact sum_congr rfl fun a _ => congrArg (total N n h) (step_comm ..)

theorem telescope (N n : ℕ) (h : Signal) (x : Point) :
    total N (n+1) (diff n h) x = total N n h (step x n N) - total N n h x := by
  rw [total]
  let f a := total N n h (step x n a)
  have z (a) : total N n (diff n h) (step x n a) = f (a+1) - f a := by
    unfold f diff
    rw [total_sub,total_step,step_add]
  simp only [z]
  rw [sum_range_sub f]
  simp [f]

theorem total_same {h k : Signal} (N : ℕ) (l : n ≤ i) (e : ∀ y, y i = x i → h y = k y) :
    total N n h x = total N n k x := by
  induction n generalizing x with
  | zero => exact e x rfl
  | succ n ih =>
    simp only [total]
    refine sum_congr rfl fun a _ => ih (by omega) (fun y t => e y ?_)
    simpa [step,show i ≠ n by omega] using t

theorem interior {h : Signal} (u : x i = 0) (l : i < n)
    (e : ∀ y : Point, y i = 0 ∨ y i = N → h y = 0) :
    total N n (diff i h) x = 0 := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    by_cases c : i=n
    · subst i
      rw [telescope]
      have k (z : Point) (w : z n = 0 ∨ z n = N) : total N n h z = 0 := by
        rw [total_same (k:=fun _ => 0) N (le_refl n) (fun y p => e y (by rwa [p])),total_zero]
      rw [k _ (Or.inr (by simp [step,u])),k x (.inl u),sub_self]
    rw [total]
    exact sum_eq_zero fun a _ => ih (by simpa [step,c]) (by omega)

#print axioms telescope
#print axioms interior

end
end ThreeCubesResearch.HA.Grid
