import Dec30NXTraceLimit

/-! Every bounded interval for the ratio bounds the pair sum on nonzero levels. -/

namespace ThreeCubesResearch.NX
open Filter Topology

set_option maxHeartbeats 2000000

namespace Root.Trace

open Runge

theorem forbidden {n : ℤ} (hn : n≠0) {c Z t m₀ q : ℕ → ℤ} {α : ℝ}
    (h : ∀ i, Trace n (c i) (Z i) (t i) (m₀ i) (q i))
    (hc : Tendsto (fun i => (c i:ℝ)) atTop atTop)
    (hx : Tendsto (fun i => ratio (Z i) (c i)) atTop (𝓝 α)) :
    False := by
  obtain ⟨j,e,eq⟩ := stable h hc hx
  have hj : j≠0 := by
    intro f
    obtain ⟨i,hi,hbig⟩ :=
      (eq.and (hc.eventually (eventually_gt_atTop ((ceiling n):ℝ)))).exists
    have h0 := h i
    rw [hi,f] at h0
    exact not_le_of_gt hbig (by exact_mod_cast h0.zero hn)
  have nz : α≠0 := by
    intro a
    simp [a,top] at e
    exact hj e
  have hw : Tendsto (fun i => invC (c i)) atTop (𝓝 0) := by
    simpa [invC] using! hc.inv_tendsto_atTop
  have hq : (j:ℚ)/16≠0 := div_ne_zero (by exact_mod_cast hj) (by norm_num)
  refine impossible (n:=(n:ℚ)) (by exact_mod_cast hn) hq (fun i => (h i).hc) hx hw nz ?_
  filter_upwards [eq] with i hi
  have line := (h i).surface
  rw [hi] at line
  push_cast
  exact line

theorem capped {n : ℤ} (hn : n≠0) (K : ℤ) :
    ∃ M : ℤ, ∀ c Z t m₀ q, Trace n c Z t m₀ q → |Z|≤K*c → c≤M := by
  by_contra! bad
  choose c Z t m₀ q h hZ hg using fun i : ℕ => bad i
  have hc : Tendsto (fun i => (c i:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro i
    exact_mod_cast (hg i).le
  let u (i : ℕ) := ratio (Z i) (c i)
  have hu (i : ℕ) : u i ∈ Set.Icc (-(K:ℝ)) K := by
    apply abs_le.mp
    have hi : 0<(c i:ℝ) := by exact_mod_cast (h i).hc
    rw [show u i=(Z i:ℝ)/c i by rfl,abs_div,abs_of_pos hi]
    exact (div_le_iff₀ hi).mpr (by exact_mod_cast hZ i)
  obtain ⟨α,_,φ,inc,lim⟩ := isCompact_Icc.tendsto_subseq hu
  exact forbidden (α:=α) hn (fun i => h (φ i)) (hc.comp inc.tendsto_atTop) lim

#print axioms forbidden
#print axioms capped
end Root.Trace

end ThreeCubesResearch.NX
