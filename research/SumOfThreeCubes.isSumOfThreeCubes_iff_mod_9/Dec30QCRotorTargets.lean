import Dec30QCRotorVisit

/-! Recovering a whole character from arbitrarily accurate single-coordinate targets. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
variable [ρ : Arity]
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


theorem dense_members {A : Set X} (ha : IsCompact A) (hl : ∀ x ∈ A, Law P x)
    (hd : ∀ a : G, ∀ t : T, ∀ ε > (0:ℝ), ∃ x ∈ A, dist (x a) t < ε)
    (hy : Law P y) : y ∈ A := by
  have exact_at (a : G) : ∃ x ∈ A, x a = y a := by
    have h : y a ∈ closure ((fun x : X => x a) '' A) := by
      apply Metric.mem_closure_iff.mpr
      intro ε he
      obtain ⟨x,hx,e⟩ := hd a (y a) ε he
      exact ⟨x a,⟨x,hx,rfl⟩,by rwa [dist_comm]⟩
    rw [(ha.image (continuous_apply a)).isClosed.closure_eq] at h
    exact h
  let B (n : ℕ) := A ∩ {x : X | x (bottom n) = y (bottom n)}
  have bc (n) : IsClosed (B n) :=
    ha.isClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
  have full (n) : (B n).Nonempty := by
    obtain ⟨x,hx,e⟩ := exact_at (bottom n)
    exact ⟨x,hx,e⟩
  have dec (n : ℕ) : B (n+1) ⊆ B n := by
    rintro x ⟨hx,h⟩
    refine ⟨hx,(hl x hx).congr hy (a:=bottom (n+1)) ?_ h⟩
    intro i
    simp [bottom]
  obtain ⟨x,h⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed B dec full
      (bc 0).isCompact bc
  have hx := Set.mem_iInter.mp h
  have xA := (hx 0).1
  suffices x = y from this ▸ xA
  ext a
  obtain ⟨N,hN⟩ := low_at a
  exact (hl x xA).congr hy hN (hx N).2

def tol (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
omit ρ in
theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity
omit ρ in
theorem tol_zero : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

omit ρ in
theorem vanishing {r : ℕ → ℝ} (hr : ∀ i, |r i| < tol i) :
    Tendsto r atTop (𝓝 0) :=
  squeeze_zero_norm (fun n => (hr n).le) tol_zero

omit ρ in
theorem converge {u : ℕ → T} {t : T} (h : ∀ i, dist (u i) t < tol i) :
    Tendsto u atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (fun i => (h i).le) tol_zero

#print axioms dense_members

end
end Rotor

end ThreeCubesResearch.QC
