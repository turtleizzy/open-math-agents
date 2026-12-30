import Dec30APOutside

/-! Finite errors in a linear combination of prime indicators. -/
namespace ThreeCubesResearch.AP

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open CubeDetect
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {u' : ℤ} {T : List ℤ}

theorem correction {F : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun s => value F s+u*Real.log (s-1)) (𝓝[>] 1) (𝓝 c))
    {d : ℝ} (n : d≠0) (j : ∀ᶠ p in atTop, F p=d*flag A p) :
    Rate A (u/d) := by
  obtain ⟨N,b⟩ := eventually_atTop.mp j
  let G (p : ℕ) (s : ℝ) := (F p-d*flag A p)*(p:ℝ)^(-s)
  let T := Icc 1 N
  let H (s : ℝ) := ∑ p ∈ T, G p s
  have l : Tendsto H (𝓝[>] 1) (𝓝 (H 1)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    apply tendsto_finsetSum
    intro p hp
    have q : 0<(p:ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
    exact (continuous_const.mul ((Real.continuous_const_rpow q.ne').comp
      continuous_neg)).continuousAt
  refine ⟨(c-H 1)/d,((h.sub l).div_const d).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have v : 1< s := hs
  have e : HasSum (fun p => G p s) (H s) := by
    apply hasSum_sum_of_ne_finset_zero
    intro p hp
    by_cases i : p=0
    · simp [G,i,Real.zero_rpow (by linarith : -s≠0)]
    have w : N≤ p := by simp [T] at hp;omega
    simp [G,b p w]
  have u := e.add ((flag_sum A v).hasSum.mul_left d)
  have r : value F s = H s + d*value (flag A) s := by
    apply HasSum.tsum_eq
    apply u.congr_fun
    intro p
    unfold G
    ring
  rw [r]
  field_simp
  ring

#print axioms correction

theorem zero_rate (h : ∀ᶠ p in atTop, ¬A p) : Rate A 0 := by
  rw [←zero_div (1:ℝ)]
  apply correction (F:=fun _ => 0) (c:=0) _ one_ne_zero
  · filter_upwards [h] with p a
    simp [flag,a]
  simp [value]

#print axioms zero_rate
end

end ThreeCubesResearch.AP
