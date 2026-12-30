import Dec30QCDrawBatch

/-! Rescaling all four estimates of a guard together. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

open QC.Draw Stride FX.Mesh
variable {m a b c : ℤ} {A : Anchor m} {K : Pack A} {p q d L g : ℕ}


variable {U k : ℕ} {r t Q : ℤ}

variable {β γ C V : ℝ}

theorem raise_linear {x y u v : ℝ} (h : u*x ≤ C*v)
    (p : 1 ≤ V) (s : y ≤ V*x) (a : 0 ≤ u) (b : 0 ≤ C*v) : u*y ≤ (V^2*C)*v :=
  calc
    _ ≤ u*(V*x) := mul_le_mul_of_nonneg_left s a
    _ = V*(u*x) := by ring
    _ ≤ V*(C*v) := mul_le_mul_of_nonneg_left h (by linarith)
    _ ≤ V^2*(C*v) := mul_le_mul_of_nonneg_right (by nlinarith) b
    _ = _ := by ring

theorem raise_guard {x : Vec} (h : Guard C β q x) (cp : 0 < C) (p : 1 ≤ V)
    (s : (q:ℝ)^γ ≤ V*(q:ℝ)^β) : Guard (V^2*C) γ q x := by
  refine ⟨raise_linear h.bound p s (by exact_mod_cast sz_nonneg x) (by positivity),?_,?_,?_⟩
  · intro v nv e
    calc
      _ ≤ (V*(q:ℝ)^β)^2 := pow_le_pow_left₀ (by positivity) s 2
      _ = V^2*((q:ℝ)^β)^2 := mul_pow ..
      _ ≤ V^2*(C*q*(sz v:ℝ)) := mul_le_mul_of_nonneg_left (h.spread v nv e) (sq_nonneg _)
      _ = _ := by ring
  · intro v nv e
    have z := sz_one v nv
    simpa only [one_mul] using raise_linear
      (show 1*(q:ℝ)^β ≤ C*(sz v:ℝ) by rw [one_mul];exact h.normal v nv e)
      p s zero_le_one (by positivity)
  obtain ⟨r,j,b⟩ := h.span
  have r0 : 0 ≤ r := by
    obtain ⟨u,_,_,_,_,_,f,_⟩ := j
    exact (sz_nonneg u).trans f
  exact ⟨r,j,raise_linear b p s (by exact_mod_cast r0) (by positivity)⟩

#print axioms raise_guard

end
end ThreeCubesResearch.RN
