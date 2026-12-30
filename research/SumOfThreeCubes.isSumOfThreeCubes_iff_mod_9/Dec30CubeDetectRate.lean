import Dec30CubeDetectGroup

/-! The prime Dirichlet series of a condition, with its logarithmic coefficient at one. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

def flag (A : ℕ → Prop) (p : ℕ) : ℝ := if A p then 1 else 0

def Rate (A : ℕ → Prop) (w : ℝ) : Prop :=
  ∃ c : ℝ, Tendsto (fun s => value (flag A) s+w*Real.log (s-1)) (𝓝[>] 1) (𝓝 c)

theorem flag_sum (A : ℕ → Prop) (h : 1< s) :
    Summable fun p : ℕ => flag A p * (p:ℝ)^(-s) := by
  apply Summable.of_nonneg_of_le _ _ (Real.summable_nat_rpow.mpr (by linarith : -s < -1))
  · intro p
    unfold flag
    split <;> positivity
  intro p
  unfold flag
  split <;> simp
  positivity

theorem Rate.sub (h : Rate A w) (g : Rate B u)
    (r : ∀ p, B p → A p) (v : ∀ p, D p ↔ A p ∧ ¬B p) :
    Rate D (w-u) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  refine ⟨a-b,(h.sub g).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have t : 1< s := hs
  have e : value (flag D) s = value (flag A) s-value (flag B) s := by
    rw [value,value,value,←(flag_sum A t).tsum_sub (flag_sum B t)]
    apply tsum_congr
    intro p
    by_cases j : B p
    · simp [flag,v,j,r p j]
    simp [flag,v,j]
  rw [e]
  ring

theorem Rate.same (h : Rate A w) (f : A=B) (e : w=u) : Rate B u := f ▸ e ▸ h

#print axioms Rate.sub
end

end ThreeCubesResearch.CubeDetect
