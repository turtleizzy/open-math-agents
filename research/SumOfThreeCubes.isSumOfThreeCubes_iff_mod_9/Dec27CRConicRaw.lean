import Dec27CRConicShift

/-! Deterministic bounds for a cubic-root row in a fixed window. -/

namespace ThreeCubesResearch.CR

structure Raw (M U z : ℤ) : Prop where
  pos : 0 < U
  unit : IsCoprime U 6
  dvd : U ∣ 3*M-z^3
  res : 3 ∣ U+z
  low : U ≤ 3*(U+z)
  high : 2*(U+z) ≤ U
  size : 12*M ≤ U^3

variable {p P Q U M z k a : ℤ}

theorem Raw.bound (h : Raw M U z) :
    ∃ B : ℤ, 4*(3*M-z^3)=U*(U^2+3*B) ∧ 2*B ≤ U^2 := by
  have h3 : IsCoprime (3:ℤ) U :=
    (h.unit.of_isCoprime_of_dvd_right (by decide : (3:ℤ)∣6)).symm
  obtain ⟨A,hA⟩ := h.res
  obtain ⟨w,hw⟩ := h.dvd
  have hd : 3 ∣ 4*w-U^2 := by
    apply h3.dvd_of_dvd_mul_left
    refine ⟨4*M-4*A*(z^2-z*U+U^2)+U^3,?_⟩
    linear_combination -4*hw-4*(z^2-z*U+U^2)*hA
  obtain ⟨B,hB⟩ := hd
  have he : 4*(3*M-z^3)=U*(U^2+3*B) := by
    linear_combination 4*hw+U*hB
  refine ⟨B,he,?_⟩
  have hp := h.pos
  have h1 : 0 ≤ -3*z := by linarith [h.high]
  have h2 : -3*z ≤ 2*U := by linarith [h.low]
  have h3' := pow_le_pow_left₀ h1 h2 3
  apply le_of_mul_le_mul_left _ hp
  linarith only [h3',he,h.size,show 0 < U^3 by positivity]

theorem Raw.index (h : Raw M (P*Q) z) (hQ : 0 < Q)
    (hz : P*Q+z=3*(a+Q*k)) (ha : 12*|a| ≤ P*Q) :
    4*|k| ≤ P := by
  have h1 := h.low
  have h2 := h.high
  have h3 := h.pos
  have h4 : -(P*Q) ≤ 4*Q*k ∧ 4*Q*k ≤ P*Q := by
    constructor <;> linarith [le_abs_self a,neg_le_abs a]
  apply le_of_mul_le_mul_right _ hQ
  rw [mul_assoc,←abs_of_pos hQ,←abs_mul,←abs_of_pos (by decide : (0:ℤ)<4),←abs_mul]
  rw [abs_of_pos hQ]
  apply abs_le.mpr
  constructor <;> linarith only [h4]

theorem Raw.odd (h : Raw M U z) : ¬ (2:ℤ) ∣ U := by
  have h2 := h.unit.of_isCoprime_of_dvd_right (by decide : (2:ℤ) ∣ 6)
  exact Int.prime_two.coprime_iff_not_dvd.mp h2.symm

#print axioms Raw.bound
#print axioms Raw.index
end ThreeCubesResearch.CR
