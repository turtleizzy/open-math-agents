import Dec30VTTrack

/-! Simultaneous interval estimate before absorbing the logarithmic end effects. -/
namespace ThreeCubesResearch.VT.Log

open Polynomial Finset CubeDetect WT
open scoped Classical

set_option maxHeartbeats 1900000

noncomputable section

variable {f : ℕ → ℕ} {m : ℤ} {k t a b : ℕ}

theorem whole (r : Track f) (z : Noncube m) (h : Quiet f m k t)
    (v : digits (digits (volume m)) ≤ start a)
    (i : k ≤ start a) (l : start b ≤ k+t) :
    3*start b ≤ 3*start a + 2*(∑ p∈WT.support m, size p) := by
  by_cases w : a≤b
  · have y := occupied place (T:=Ico a b) (assigned _) z
      (fun j _ => defined j) (fun _ _ _ _ u => distinct u) (by
        intro j e
        obtain ⟨u,x⟩ := mem_Ico.mp e
        have d := grows.monotone u
        exact complete r z h (v.trans d) (i.trans d) ((grows.monotone x).trans l))
    have q : cost dictionary (WT.support m) ≤ ∑ p∈WT.support m, size p :=
      sum_le_sum (fun p _ => (properties p).2.2.1)
    have e := spans w
    omega
  have u := grows.monotone (le_of_not_ge w)
  omega

theorem interval (r : Track f) (z : Noncube m) (h : Quiet f m k t) :
    3*t ≤ 2*(∑ p∈WT.support m, size p) + 3*digits (digits (volume m)) +
      12*size (2*(k+t)+4) := by
  let x := max k (digits (digits (volume m)))
  by_cases w : x≤k+t
  · obtain ⟨i,l⟩ := position x
    obtain ⟨u,q⟩ := position (k+t)
    have e := whole r z h ((le_max_right _ _).trans l.le) ((le_max_left _ _).trans l.le) u
    have c (s : ℕ) (b : s≤k+t) : width (page s) ≤ 2*size (2*(k+t)+4) := by
      have a := left s
      exact (short _).trans (Nat.mul_le_mul_left _ (increasing (by omega)))
    have d := c x w
    have g := c (k+t) le_rfl
    rw [advance] at e q
    unfold x at *
    omega
  unfold x at w
  omega

#print axioms whole
#print axioms interval

end

end ThreeCubesResearch.VT.Log
