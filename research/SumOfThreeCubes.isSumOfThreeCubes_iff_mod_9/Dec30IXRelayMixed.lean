import Mathlib

/-! A common rational direction for the two transported forms. -/
namespace ThreeCubesResearch.IX.Relay

open Polynomial

/-- A shared point at zero modulo an arbitrary principal ideal gives
the same divisor in the resultant, with the prescribed size arguments. -/
theorem at_zero {R : Type*} [CommRing R] {f g : R[X]} {r : R}
    {m n : ℕ} (h : 0 < m+n) (hf : r ∣ f.coeff 0) (hg : r ∣ g.coeff 0) :
    r ∣ f.resultant g m n := by
  let i : Fin (m+n) := ⟨0,h⟩
  have hrow (j : Fin (m+n)) : r ∣ sylvester f g m n i j := by
    induction j using Fin.addCases with
    | left j =>
      simp [sylvester, i, Set.mem_Icc]
      split
      · exact hg
      · exact dvd_zero _
    | right j =>
      simp [sylvester, i, Set.mem_Icc]
      split
      · exact hf
      · exact dvd_zero _
  rw [resultant, ← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.dvd_sum
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  apply dvd_mul_of_dvd_right
  apply dvd_trans (hrow (σ i))
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

/-- Normalize the run length to one and take a comparison point strictly
before the incoming coverage ends. -/
theorem mixed_cross {x y : ℝ} (hx : 3/4 < x) (hy : 1/2 < y)
    (hy' : y ≤ 1)
    (hb : ∀ t : ℝ, 0 < t → t < x → 1-t < y →
      min t (y-(1-t)) ≤ 1-t) : False := by
  let t := (x + 3/4)/2
  have ht : 3/4 < t := by unfold t; linarith
  have hb' := hb t (by linarith) (by unfold t; linarith) (by linarith)
  have h : y-(1-t) ≤ t := by linarith
  rw [min_eq_right h] at hb'
  linarith

#print axioms at_zero
#print axioms mixed_cross

end ThreeCubesResearch.IX.Relay
