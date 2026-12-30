import Dec30LFSymbol

/-! Relating the central quarter of the residue interval to the real part of a character. -/
namespace ThreeCubesResearch.LF

open Finset AddChar ZMod ComplexConjugate
open scoped Classical
set_option maxHeartbeats 1400000

noncomputable section

variable {q : ℕ} [NeZero q] {a b d t : ZMod q} {x y z r : ℤ} {v w u : Point q}

open Real

theorem re_eq (a : ZMod q) :
    (stdAddChar a).re = Real.cos (2*(π*(a.valMinAbs:ℝ)/q)) := by
  have e := ZMod.stdAddChar_coe (N:=q) a.valMinAbs
  rw [ZMod.coe_valMinAbs] at e
  rw [e,show 2*(π:ℂ)*Complex.I*a.valMinAbs/q =
    ((2*(π*(a.valMinAbs:ℝ)/q):ℝ):ℂ)*Complex.I by push_cast;ring]
  simp [Complex.exp_re]

theorem phase_nn (a : ZMod q) (h : 4*|a.valMinAbs| ≤ (q:ℤ)) :
    0 ≤ (stdAddChar a).re := by
  have p : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have d : (4:ℝ)*|(a.valMinAbs:ℝ)| ≤ q := by exact_mod_cast h
  rw [re_eq]
  have t : |2*(π*(a.valMinAbs:ℝ)/q)| ≤ π/2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_div,
      abs_of_pos p,abs_mul,abs_of_pos pi_pos]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left d pi_pos.le]
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp t).1 (abs_le.mp t).2

theorem penalty_bound (a : ZMod q) :
    16*(a.valMinAbs:ℝ)^2 ≤ penalty a * (q:ℝ)^2 := by
  have p : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have v := valMinAbs_mem_Ioc a
  have t : |a.valMinAbs| *2 ≤ (q:ℤ) := by
    rw [abs_eq_max_neg];obtain ⟨l,u⟩ := v;omega
  have w : |(a.valMinAbs:ℝ)| *2 ≤ q := by exact_mod_cast t
  have k : |π*(a.valMinAbs:ℝ)/q| ≤ π/2 := by
    rw [abs_div,abs_of_pos p,abs_mul,abs_of_pos pi_pos]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left w pi_pos.le]
  have g := Real.mul_abs_le_abs_sin k
  have e := pow_le_pow_left₀ (by positivity) g 2
  rw [mul_pow,sq_abs,sq_abs,Real.sin_sq_eq_half_sub] at e
  rw [penalty,re_eq]
  field_simp at e
  rw [show 2*(π*(a.valMinAbs:ℝ)/q) = 2*π*a.valMinAbs/q by ring]
  nlinarith only [e]

#print axioms phase_nn
#print axioms penalty_bound

end
end ThreeCubesResearch.LF
