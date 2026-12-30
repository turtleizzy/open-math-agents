import Dec30QCDrawPower

/-! Rounding the two scales while preserving the transference inequalities. -/
namespace ThreeCubesResearch.QC

namespace Draw

variable {β : ℝ} {q : ℕ}

noncomputable def reach (β : ℝ) (q : ℕ) := ⌈32*(q:ℝ)^(1-β)⌉₊

structure Range (q : ℕ) (β : ℝ) : Prop where
  pos : 0 < q
  p : 0 < (cutoff β q:ℤ)
  h : 0 < (reach β q:ℤ)
  small : (cutoff β q:ℤ)^3 ≤ (q:ℤ)^2
  enough : 16*(q:ℤ) ≤ (reach β q:ℤ)*(cutoff β q:ℤ)
  lower : (q:ℝ)^β ≤ 2*(cutoff β q:ℝ)
  upper : (reach β q:ℝ)*(q:ℝ)^β ≤ 33*(q:ℝ)
  easy : (q:ℝ)^β ≤ (q:ℝ)

theorem extent (hb : 0 ≤ β) (ht : 3*β ≤ 2) (hq : 0 < q) : Range q β := by
  have p : 0 < (q:ℝ) := by positivity
  let W := (q:ℝ)^β
  let D := cutoff β q
  let H := reach β q
  have d : 0 < D := Nat.floor_pos.mpr (Real.one_le_rpow (one hq) hb)
  have wp : 0 < W := by unfold W; positivity
  have high : W ≤ (q:ℝ) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (one hq) (by linarith : β ≤ 1)
  have lower : W ≤ 2*(D:ℝ) := by
    have e : W < (D:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [one d]
  have low : 32*(q:ℝ) ≤ H*W := by
    have u : 32*(q:ℝ)^(1-β) ≤ (H:ℝ) := Nat.le_ceil _
    apply le_trans _ (mul_le_mul_of_nonneg_right u wp.le)
    unfold W
    rw [mul_assoc,← Real.rpow_add p,sub_add_cancel,Real.rpow_one]
  have a : 0 < H := by
    by_contra! e
    have z : H=0 := by omega
    rw [z,Nat.cast_zero] at low
    linarith
  refine ⟨hq,by exact_mod_cast d,by exact_mod_cast a,?_,?_,lower,?_,high⟩
  · have e : (D:ℝ)^3 ≤ (q:ℝ)^2 := by
      apply (pow_le_pow_left₀ (by positivity) (cutoff_le β q) 3).trans
      rw [← Real.rpow_mul_natCast p.le,← Real.rpow_natCast _ 2]
      apply Real.rpow_le_rpow_of_exponent_le (one hq)
      push_cast
      linarith
    exact_mod_cast e
  · have e : 16*(q:ℝ) ≤ H*(D:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) H)]
    exact_mod_cast e
  · have u : (H:ℝ) < 32*(q:ℝ)^(1-β)+1 := Nat.ceil_lt_add_one (by positivity)
    have e := mul_le_mul_of_nonneg_right u.le wp.le
    unfold W at e
    rw [add_mul,mul_assoc,← Real.rpow_add p,sub_add_cancel,Real.rpow_one,one_mul] at e
    change (H:ℝ)*W ≤ 33*(q:ℝ)
    change (H:ℝ)*W ≤ 32*(q:ℝ)+W at e
    linarith

#print axioms extent

end Draw

end ThreeCubesResearch.QC
