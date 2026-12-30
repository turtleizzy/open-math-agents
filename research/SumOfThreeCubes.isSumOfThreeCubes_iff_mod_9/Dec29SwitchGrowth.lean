import Dec29RootBarrierLevel
import Mathlib.Analysis.SpecificLimits.Normed

/-! Absorbing every fixed power of the length of a logarithmic window. -/
namespace ThreeCubesResearch.Switch

open Filter RootBarrier

theorem exponential (Z Y d : ℕ) :
    ∃ N : ℕ, ∀ t : ℕ, N≤ t → Z*(1+Y*(t+1))^d<2^t := by
  let A := Z*(1+2*Y)^d
  have u := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).const_mul (A:ℝ)
  have v := u.eventually (gt_mem_nhds (by simp : (A:ℝ)*0<1))
  obtain ⟨k,h⟩ := eventually_atTop.1 v
  refine ⟨k+1,fun t l => ?_⟩
  have s : (A:ℝ)*((t:ℝ)^d/2^t)<1 := h t (by omega)
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at s
  have e : A*t^d<2^t := by exact_mod_cast s
  have r : 1+Y*(t+1)≤(1+2*Y)*t := by nlinarith
  apply lt_of_le_of_lt (Nat.mul_le_mul_left Z (Nat.pow_le_pow_left r d))
  rw [mul_pow,←mul_assoc]
  exact e

theorem logarithmic (Z R : ℤ) (E d : ℕ) :
    ∃ N : ℕ, ∀ q : ℕ, N≤ q → ∃ j : ℕ, R*(q:ℤ)^4 < (2:ℤ)^j ∧
      ∀ r : ℕ, r≤1+3*E*j → Z*(r:ℤ)^d < (q:ℤ) := by
  obtain ⟨w,m⟩ := window_size |R| 2 2 1
  obtain ⟨u,s⟩ := exponential Z.natAbs (3*E*w) d
  refine ⟨2^u,fun q l => ?_⟩
  let t := Nat.log 2 q
  have qp : 0< q := (by positivity : 0<2^u).trans_le l
  have b : 2^t≤ q := Nat.pow_log_le_self _ qp.ne'
  have e : u≤ t := (Nat.le_log_iff_pow_le (by decide) qp.ne').mpr l
  refine ⟨w*(t+1),?_,fun r hr => ?_⟩
  · have y : q≤2*(2^t)^1 := by
      simpa [pow_succ,mul_comm] using (Nat.lt_pow_succ_log_self (by decide : 1<2) q).le
    have c : (q:ℤ)^4≤(↑(2*(2^t)^1:ℕ):ℤ)^5 := by
      exact_mod_cast (Nat.pow_le_pow_left y 4).trans (Nat.pow_le_pow_right (by positivity) (by decide : 4≤5))
    exact lt_of_le_of_lt (mul_le_mul (le_abs_self R) c (by positivity) (abs_nonneg _)) (m t)
  · rw [←mul_assoc] at hr
    have y := (Nat.mul_le_mul_left Z.natAbs (Nat.pow_le_pow_left hr d)).trans_lt ((s t e).trans_le b)
    have a : (Z.natAbs:ℤ)*(r:ℤ)^d<(q:ℤ) := by exact_mod_cast y
    apply lt_of_le_of_lt _ a
    rw [Int.natCast_natAbs]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

#print axioms logarithmic

end ThreeCubesResearch.Switch
