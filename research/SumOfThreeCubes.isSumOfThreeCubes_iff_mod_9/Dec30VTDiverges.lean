import Dec30CubeDetectProgression
import Dec30CBReflectLimit

/-! Prime divisors at which a fixed noncube is impossible. -/
noncomputable section
namespace ThreeCubesResearch.VT.Ban

open CubeDetect Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 2400000

variable {m : ℤ}

def pass (m : ℤ) (n : ℤ) :=
  ∀ p : ℕ, Detect 3 m p → ¬(p:ℤ)∣n

theorem large (v : Noncube m) (B : ℝ) :
    ∃ S : Finset ℕ, (∀ p∈S, Detect 3 m p) ∧ B<∑ p∈S, (1:ℝ)/p := by
  obtain ⟨c,h⟩ := progression (show 0<3 by decide) (dvd_refl 3) v
  have i : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (tendsto_id.sub_const (1:ℝ) :
        Tendsto (fun s : ℝ => s-1) (𝓝 1) (𝓝 (1-1)))
    filter_upwards [self_mem_nhdsWithin] with s g
    exact show 0<s-1 from sub_pos.mpr (show 1<s from g)
  have t : Tendsto (fun s : ℝ => 2/(3*((3:ℕ).totient:ℝ))*Real.log (s-1))
      (𝓝[>] 1) atBot := Tendsto.const_mul_atBot
    (by have := Nat.totient_pos.mpr (by decide : (0:ℕ)<3);positivity)
    (Real.tendsto_log_nhdsGT_zero.comp i)
  obtain ⟨s,x,y,z⟩ := ((h.eventually (lt_mem_nhds (show c-1<c by linarith))).and
    ((t.eventually (eventually_lt_atBot (c-1-B))).and
      (self_mem_nhdsWithin (s:=Set.Ioi (1:ℝ))))).exists
  have r : B<value (flag (Detect 3 m)) s := by
    change 2/(3*((3:ℕ).totient:ℝ))*Real.log (s-1)<c-1-B at y
    linarith
  by_contra! w
  apply r.not_ge
  apply (flag_sum (Detect 3 m) (show 1<s from z)).tsum_le_of_sum_le
  intro S
  refine le_trans ?_ (w (S.filter (Detect 3 m)) (fun _ j => (mem_filter.mp j).2))
  rw [sum_filter]
  refine sum_le_sum ?_
  intro p _
  unfold flag
  split
  case isTrue g =>
    rw [one_mul,one_div,←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast g.1.one_le)
      (by have := show 1<s from z;linarith)
  simp

theorem modulus (v : Noncube m) {ε : ℝ} (u : 0<ε) :
    ∃ M : ℕ, 0<M ∧ (M.totient:ℝ)≤ε*M ∧
      ∀ n : ℤ, pass m n → M.Coprime n.natAbs := by
  obtain ⟨S,h,l⟩ := large v (-Real.log ε)
  refine ⟨∏ p ∈ S, p,prod_pos (fun p i => (h p i).1.pos),?_,?_⟩
  · have e (p : ℕ) (i : p ∈ S) : 1-(1:ℝ)/p ≤ Real.exp (-(1/(p:ℝ))) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have W (p : ℕ) (i : p ∈ S) : 0≤ 1-(1:ℝ)/p :=
      sub_nonneg.mpr (div_le_self (by positivity) (by exact_mod_cast (h p i).1.one_le))
    rw [Bridge.Reflect.ratio (fun p i => (h p i).1),Nat.cast_prod,mul_comm ε]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (prod_le_prod W e)
    rw [←Real.exp_sum,sum_neg_distrib,←Real.le_log_iff_exp_le u]
    linarith only [l]
  intro n z
  exact Nat.coprime_prod_left_iff.mpr fun p i =>
    (h p i).1.coprime_iff_not_dvd.mpr (fun k => z p (h p i) (Int.natAbs_dvd_natAbs.mp (by simpa using k)))

#print axioms large
#print axioms modulus

end ThreeCubesResearch.VT.Ban
end
