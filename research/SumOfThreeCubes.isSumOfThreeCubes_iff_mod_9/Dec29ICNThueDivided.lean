import Dec29ICNThueBranches

/-! After formal substitution, divided derivatives introduce no new denominators. -/
namespace ThreeCubesResearch.ICN.Thue
open PowerSeries
noncomputable section
local notation "δ" => PowerSeries.derivative ℚ

def B : S := 1-108*X^2

lemma B_mem : B ∈ O := by
  have h : (X:S) ∈ O := ix ▸ mem_O X
  exact O.sub_mem O.one_mem (O.mul_mem (by simp) (O.pow_mem h 2))

lemma deriv_num : δ 108 = 0 := by
  simpa only [Nat.cast_ofNat] using Derivation.map_natCast (δ) 108

lemma deriv_B : δ B = -216*X := by
  unfold B
  rw [map_sub,PowerSeries.derivative_one,Derivation.leibniz,PowerSeries.derivative_pow,
    derivative_X]
  simp only [deriv_num, smul_eq_mul]
  norm_num
  ring

lemma div_integral {f : S} (hf : f ∈ O) (j : ℕ) :
    ∃ g ∈ O, (δ)^[j] f = (j.factorial:S)*g := by
  obtain ⟨A,rfl⟩ := hf
  refine ⟨ι (PowerSeries.mk fun k => ((k+j).choose j:ℤ) * coeff (k+j) A), mem_O _, ?_⟩
  ext k
  rw [coeff_iterate_derivative,←nsmul_eq_mul (α:=S),map_nsmul,coeff_ι,coeff_ι,
    coeff_mk,Nat.ascFactorial_eq_factorial_mul_choose]
  simp only [nsmul_eq_mul,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc]

lemma normalize {f : ℕ → S}
    (h : ∀ j : ℕ, ((j:S)+1)*f (j+1)=B*δ (f j)+216*(j:S)*X*f j) (j : ℕ) :
    (j.factorial:S)*f j = B^j*(δ)^[j] (f 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have dh := congrArg (δ) ih
    simp only [Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,
      PowerSeries.derivative_pow,deriv_B,mul_zero,add_zero] at dh
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Function.iterate_succ_apply']
    have aux : B*((j:S)*B^(j-1))=(j:S)*B^j := by
      cases j with
      | zero => simp
      | succ j => rw [Nat.succ_sub_one,pow_succ]; ring
    linear_combination (j.factorial:S)*h j + B*dh + 216*(j:S)*X*ih -
      216*X*((δ)^[j] (f 0))*aux

theorem integral_derivatives {f : ℕ → S}
    (h : ∀ j : ℕ, ((j:S)+1)*f (j+1)=B*δ (f j)+216*(j:S)*X*f j)
    (hf : f 0 ∈ O) (j : ℕ) : f j ∈ O := by
  obtain ⟨g,hg,he⟩ := div_integral hf j
  have hn : (j.factorial:S) ≠ 0 := by
    intro t
    have u := congrArg constantCoeff t
    rw [map_natCast,map_zero] at u
    exact j.factorial_ne_zero (by exact_mod_cast u)
  have id : f j=B^j*g := by
    apply mul_left_cancel₀ hn
    rw [normalize h,he]
    ring
  rw [id]
  exact O.mul_mem (O.pow_mem B_mem j) hg

#print axioms div_integral
#print axioms normalize
#print axioms integral_derivatives
end
end ThreeCubesResearch.ICN.Thue
