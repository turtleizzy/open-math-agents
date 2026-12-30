import Dec30WTThrough

/-! The summable cost of pairs in logarithmic boxes. -/
namespace ThreeCubesResearch.WT

open Finset CubeDetect Monitor AP
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {M C ε : ℝ} {U T : Finset ℤ} {E W : ℤ → ℝ} {p k j : ℕ} {m : ℤ}

variable {i r s t a b : ℕ} {V : Finset (ℕ × ℕ)}

def slowly (d : ℕ) := (d+1)*(d+2)*(d+3)
def height (t : ℕ) := t * slowly (Nat.log 2 t)

theorem slowly_pos (d : ℕ) : 0< slowly d := by unfold slowly; positivity

theorem mono_slow : Monotone slowly := by
  intro i j h
  unfold slowly
  gcongr

theorem height_pos (h : 0< t) : 0< height t := Nat.mul_pos h (slowly_pos _)

theorem mono_height : Monotone height :=
  fun _ _ h => Nat.mul_le_mul h (mono_slow (Nat.log_mono_right h))

def width (i : ℕ) : ℝ := 1/(i+1:ℝ)
def slot (i : ℕ) : ℝ := 1/(2*((i:ℝ)+1)*(i+2))

theorem cut (i : ℕ) : (1:ℝ)/slowly i=slot i-slot (i+1) := by
  unfold slowly slot
  push_cast
  field_simp
  ring

theorem span (i : ℕ) : slot i=(width i-width (i+1))/2 := by
  unfold width slot
  push_cast
  field_simp
  ring

theorem total (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, (1:ℝ)/slowly (i+j)) ≤ 1/2 := by
  have l (i : ℕ) : (∑ j ∈ range N, (1:ℝ)/slowly (i+j)) ≤ slot i := by
    simp_rw [cut]
    have h := sum_range_sub (fun j => slot (i+j)) N
    simp only [←Nat.add_assoc,Nat.add_zero] at h
    rw [sum_sub_distrib] at h ⊢
    linarith only [h,show 0< slot (i+N) by unfold slot; positivity]
  apply (sum_le_sum (s:=range N) (fun i _ => l i)).trans
  simp_rw [span]
  have h := sum_range_sub width N
  rw [sum_sub_distrib] at h
  rw [←sum_div,sum_sub_distrib]
  have y : width 0=1 := by norm_num [width]
  linarith only [y,h,show 0< width N by unfold width; positivity]

#print axioms total
end

end ThreeCubesResearch.WT
