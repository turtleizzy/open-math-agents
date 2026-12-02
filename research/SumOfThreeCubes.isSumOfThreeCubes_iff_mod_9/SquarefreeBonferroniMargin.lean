import SquarefreeBonferroniModel
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Explicit positive margin for the chosen block truncations. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

private theorem small_factor {x : ℝ} (hx : 0≤x) (u : x≤1/211) :
    Real.exp (-(211/210)*x)≤1-x := by
  have pos : 0<1-x := by linarith
  have lower := Real.one_sub_inv_le_log_of_pos pos
  have h : -(211/210)*x ≤ 1-(1-x)⁻¹ := by
    apply (mul_le_mul_iff_of_pos_right pos).mp
    rw [sub_mul,inv_mul_cancel₀ pos.ne']
    nlinarith [mul_nonneg hx (sub_nonneg.mpr u)]
  exact (Real.le_log_iff_exp_le pos).mp (h.trans lower)

theorem survival_exp (xs : List ℝ) (good : ∀x∈xs, 0≤x ∧ x≤1/211) :
    Real.exp (-(211/210)*xs.sum)≤survival xs := by
  induction xs with
  | nil => simp [survival]
  | cons x xs ih =>
    obtain ⟨hx,hu⟩ := good x (by simp)
    have h := ih (fun y hy => good y (by simp [hy]))
    rw [List.sum_cons,mul_add,Real.exp_add,survival]
    exact mul_le_mul (small_factor hx hu) h (Real.exp_pos _).le (by linarith)

private theorem exp_bound : Real.exp (211/100)<83/10 := by
  have h := Real.exp_bound_div_one_sub_of_interval (x:=(11/200:ℝ)) (by norm_num) (by norm_num)
  have h0 := Real.exp_pos (11/200)
  have h1 := Real.exp_pos 1
  have H : Real.exp (211/100)=(Real.exp 1*Real.exp (11/200))^2 := by
    rw [←Real.exp_add,pow_two,←Real.exp_add]
    congr 1
    ring
  rw [H]
  have hu : Real.exp 1 < 27183/10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hv : Real.exp (11/200:ℝ)≤200/189 := by convert h using 1 <;> norm_num
  calc
    _ ≤ ((27183/10000:ℝ)*(200/189))^2 := pow_le_pow_left₀ (mul_pos h1 h0).le (mul_le_mul hu.le hv h0.le (by positivity)) _
    _ < _ := by norm_num

theorem block_reciprocal (xs : List ℝ) (good : ∀x∈xs, 0≤x ∧ x≤1/211)
    (mass : xs.sum≤21/10) (r : ℕ) :
    (10/83:ℝ)<truncation xs (2*r) := by
  have hm : -(211/100:ℝ)≤ -(211/210)*xs.sum := by linarith
  have h := (Real.exp_le_exp.mpr hm).trans (survival_exp xs good)
  have inv : (10/83:ℝ)<Real.exp (-(211/100:ℝ)) := by
    rw [Real.exp_neg]
    apply (lt_inv_comm₀ (by positivity) (Real.exp_pos _)).mpr
    simpa only [show (10/83:ℝ)⁻¹=83/10 by norm_num] using exp_bound
  exact (inv.trans_le h).trans_le (model_block xs (fun x hx => ⟨(good x hx).1,(good x hx).2.trans (by norm_num)⟩) r).1

noncomputable def tailTerm (j : ℕ) : ℝ := (21/10:ℝ)^(7+2*j)/((7+2*j).factorial:ℝ)

theorem tail_ratio (j : ℕ) : tailTerm (j+1) ≤ (49/800:ℝ)*tailTerm j := by
  let k := 7+2*j
  have e : 7+2*(j+1)=k+2 := by dsimp [k];omega
  have k7 : (7:ℝ)≤k := by exact_mod_cast (show 7≤k by dsimp [k];omega)
  have fpos : (0:ℝ)<k.factorial := by exact_mod_cast k.factorial_pos
  change (21/10:ℝ)^(7+2*(j+1))/((7+2*(j+1)).factorial:ℝ) ≤ 49/800 * ((21/10:ℝ)^k/(k.factorial:ℝ))
  rw [e,pow_add,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have bound : (72:ℝ)≤((k:ℝ)+1)*((k:ℝ)+2) :=
    (show (72:ℝ)=(8:ℝ)*9 by norm_num) ▸ mul_le_mul (by linarith) (by linarith) (by norm_num : (0:ℝ)≤9) (by positivity)
  field_simp
  nlinarith only [bound]

theorem grouped_margin (N : ℕ) :
    3*(83/10:ℝ)*(∑ j ∈ range N,tailTerm j)<95/100 := by
  have geom (m : ℕ) :
      (∑ j ∈ range m,tailTerm j)+tailTerm m/(1-49/800) ≤ tailTerm 0/(1-49/800) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ];linear_combination ih+(800/751:ℝ)*tail_ratio m
  have term : 0≤tailTerm N := by dsimp [tailTerm];positivity
  have h := geom N
  unfold tailTerm at h
  norm_num at h
  change 3*(83/10:ℝ)*(∑ j ∈ range N,tailTerm j)<95/100
  change 0≤(21/10:ℝ)^(7+2*N)/((7+2*N).factorial:ℝ) at term
  dsimp [tailTerm]
  linarith

#print axioms block_reciprocal
#print axioms grouped_margin
end ThreeCubesResearch.SquarefreeBonferroni
