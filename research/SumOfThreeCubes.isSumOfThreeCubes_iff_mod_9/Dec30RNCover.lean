import Dec30RNAccount

/-! A single choice of samples satisfying all prefix estimates. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {Ω : Type} [Fintype Ω] {j N M : ℕ}

variable [Nonempty Ω] {S : Finset ℕ} {b : ℕ → Ω → ℕ}

theorem cover (M : ℕ) (s : ∀ q ∈ S, 0 < q)
    (h : ∀ q ∈ S, ∑ x, (2:ℝ)^(b q x) ≤ 3*Fintype.card Ω) :
    ∃ f : ℕ → Ω, ∀ j : ℕ, 0 < j → j ≤ M →
      ∀ q ∈ S, q ≤ 2^j → ∑ i ∈ range j, b q (f i) < 4*j := by
  let J := Ico 1 (M+1)
  let P := fun (f : Fin M → Ω) (j : ℕ) => ∑ q ∈ tests S j, charge_at b f j q
  let R : ℝ := Fintype.card (Fin M → Ω)
  have r : 0 < R := Nat.cast_pos.mpr Fintype.card_pos
  have c : ∑ j ∈ J, (3/8:ℝ)^j < 1 := by
    apply (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 3/8) (by norm_num)).trans_lt
    norm_num
  have cost : (∑ f : Fin M → Ω, ∑ j ∈ J, P f j) < R*1 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ j ∈ J, (3/8:ℝ)^j * R := sum_le_sum fun j e =>
        account s h (Nat.le_of_lt_succ (mem_Ico.mp e).2)
      _ < _ := by rw [←sum_mul,mul_comm];exact mul_lt_mul_of_pos_left c r
  obtain ⟨f,z⟩ := QC.Draw.choose_one (fun f => ∑ j ∈ J, P f j) cost
  refine ⟨extend f,fun j p u q e d => ?_⟩
  have t : j ∈ J := mem_Ico.mpr ⟨p,Nat.lt_succ_of_le u⟩
  have w : q ∈ tests S j := mem_filter.mpr ⟨e,d⟩
  have n (i v) : 0 ≤ charge_at b f i v := by unfold charge_at; positivity
  have a : charge_at b f j q ≤ P f j := single_le_sum (fun v _ => n j v) w
  have l : charge_at b f j q < 1 :=
    (a.trans (single_le_sum (f:=P f) (fun i _ => sum_nonneg fun v _ => n i v) t)).trans_lt z
  unfold charge_at at l
  rw [div_lt_iff₀ (by positivity),one_mul,show (16:ℝ) = 2^4 by norm_num,←pow_mul] at l
  by_contra! k
  exact l.not_ge (pow_le_pow_right₀ (by norm_num) k)

#print axioms cover

end
end ThreeCubesResearch.RN
