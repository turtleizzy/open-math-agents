import Dec30CubeDetectRate
import Dec30SieveScale

/-! The difference of the prime series at two scales has a positive limit. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

def next (s : ℝ) := s+(s-1)

theorem next_gt (h : 1< s) : 1< next s := by unfold next;linarith

theorem next_limit : Tendsto next (𝓝[>] 1) (𝓝[>] 1) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply tendsto_nhdsWithin_of_tendsto_nhds
    unfold next
    simpa using (tendsto_id.add (tendsto_id.sub_const (1:ℝ)) :
      Tendsto (fun s : ℝ => s+(s-1)) (𝓝 1) (𝓝 (1+(1-1))))
  filter_upwards [self_mem_nhdsWithin] with s h
  exact next_gt h

theorem Rate.difference (r : Rate A w) :
    Tendsto (fun s => value (flag A) s-value (flag A) (next s))
      (𝓝[>] 1) (𝓝 (w*Real.log 2)) := by
  obtain ⟨d,g⟩ := r
  have v := (g.sub (g.comp next_limit)).add_const (w*Real.log 2)
  rw [sub_self,zero_add] at v
  apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  have z : s-1≠0 := (sub_pos.mpr (show 1< s from h)).ne'
  dsimp only [Function.comp_apply]
  rw [show next s-1=2*(s-1) by unfold next;ring,Real.log_mul (by norm_num) z]
  ring

theorem term_upper {x : ℝ} (a : 0< x) (s : ℝ) :
    x^(-s)-x^(-next s) ≤ (s-1)*(Real.log x/x^s) := by
  have v : 1-x^(-(s-1)) ≤ (s-1)*Real.log x := by
    rw [Real.rpow_def_of_pos a]
    linarith only [Real.add_one_le_exp (Real.log x * -(s-1))]
  rw [next,neg_add,Real.rpow_add a,←mul_one (x^(-s))]
  have h := mul_le_mul_of_nonneg_left v (show 0≤ x^(-s) by positivity)
  rw [Real.rpow_neg a.le s] at h ⊢
  linarith only [show (x^s)⁻¹*(1-x^(-(s-1))) ≤ (s-1)*(Real.log x/x^s) from
    h.trans_eq (by ring)]

#print axioms Rate.difference
#print axioms term_upper
end

end ThreeCubesResearch.CubeDetect
