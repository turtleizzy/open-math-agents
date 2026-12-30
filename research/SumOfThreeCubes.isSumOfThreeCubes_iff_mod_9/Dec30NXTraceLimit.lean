import Dec30NXTraceReal

/-! The discrete coefficient converges and is eventually constant when the ratio converges. -/

namespace ThreeCubesResearch.NX
open Filter Topology

set_option maxHeartbeats 2000000

namespace Root

open Runge

theorem integer_limit {q : ℕ → ℤ} {α : ℝ}
    (h : Tendsto (fun i => (q i:ℝ)) atTop (𝓝 α)) :
    ∃ j : ℤ, (j:ℝ)=α ∧ ∀ᶠ i in atTop, q i=j := by
  have close := Metric.tendsto_nhds.mp h (1/2) (by norm_num)
  obtain ⟨k,hk⟩ := close.exists
  have eq : ∀ᶠ i in atTop, q i=q k := by
    filter_upwards [close] with i hi
    have tri := dist_triangle (q i:ℝ) α (q k:ℝ)
    rw [dist_comm α,Real.dist_eq] at tri
    have u : |(q i:ℝ)-(q k:ℝ)|<1 := by linarith only [tri,hk,hi]
    have v : |q i-q k|<1 := by exact_mod_cast u
    have := abs_lt.mp v
    omega
  refine ⟨q k,?_,eq⟩
  refine (tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds ?_).symm
  exact eq.mono (fun i he => congrArg (fun a : ℤ => (a:ℝ)) he)

namespace Trace
variable {n : ℤ} {c Z t m₀ q : ℕ → ℤ} {α : ℝ}
variable (h : ∀ i, Trace n (c i) (Z i) (t i) (m₀ i) (q i))

include h

theorem Z_large (hc : Tendsto (fun i => (c i:ℝ)) atTop atTop) :
    Tendsto (fun i => invC (Z i)) atTop (𝓝 0) := by
  have hZ : Tendsto (fun i => |(Z i:ℝ)|) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [hc.eventually (eventually_ge_atTop (K^2))] with i hi
    have hz : (c i:ℝ)≤|(Z i:ℝ)|^2 := by
      rw [sq_abs]
      exact_mod_cast (h i).nz
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (abs_nonneg _) (hi.trans hz)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa [invC,Function.comp_def] using! hZ.inv_tendsto_atTop

theorem stable (hc : Tendsto (fun i => (c i:ℝ)) atTop atTop)
    (hx : Tendsto (fun i => ratio (Z i) (c i)) atTop (𝓝 α)) :
    ∃ j : ℤ, (j:ℝ)=top n α 0 0 ∧ ∀ᶠ i in atTop, q i=j := by
  have hz := Z_large h hc
  have hw : Tendsto (fun i => invC (c i)) atTop (𝓝 0) := by
    simpa [invC] using! hc.inv_tendsto_atTop
  have lo : Tendsto (fun i => bot n (ratio (Z i) (c i)) (invC (c i)) (invC (Z i)))
      atTop (𝓝 (bot n α 0 0)) := by
    unfold bot
    exact (tendsto_const_nhds.sub (hx.mul hw)).sub ((hw.const_mul _).mul hz)
  have hi : Tendsto (fun i => top n (ratio (Z i) (c i)) (invC (c i)) (invC (Z i)))
      atTop (𝓝 (top n α 0 0)) := by
    unfold top
    exact (((((hx.pow 4).neg.add (hx.const_mul _)).sub
      (((hx.pow 2).const_mul _).mul hw)).add (hz.const_mul _)).sub ((hw.pow 2).const_mul _)).const_mul _
  have one : bot n α 0 0=1 := by simp [bot]
  have nz : bot n α 0 0≠0 := by rw [one];norm_num
  have div := hi.div lo nz
  rw [one,div_one] at div
  apply integer_limit
  refine div.congr' ?_
  filter_upwards [lo.eventually_ne nz] with i ht
  exact (div_eq_iff ht).mpr (h i).coefficient.symm

#print axioms Z_large
#print axioms stable
end Trace
end Root

end ThreeCubesResearch.NX
