import Dec27PencilShift

/-! Exclusion of the four elementary tangencies on the quartic. -/
namespace ThreeCubesResearch.QuarticPencil

variable {n U y k s : ℤ}

theorem equal_shift {a b : ℤ} (h : (a-b)^2=a^2) : b=0 ∨ b=2*a := by
  have g : b*(b-2*a)=0 := by linear_combination h
  exact (mul_eq_zero.mp g).imp_right sub_eq_zero.mp

theorem at_infinity (hr : Row n U y k s) {v : ℤ} (hv : v=0 ∨ v=U)
    (hw : (U*main n U y k s-6*n*(s-v))^2=U^2*value n U y k s) :
    s=U ∧ v=U := by
  have hu := hr.2.2.1
  have hs := hr.2.2.2.2.1
  have h0 := (estimates hr).1
  have he := (on_square hr (scaled hu.ne' hw)).1
  rw [he,←mul_pow] at hw
  rcases equal_shift hw with hz|hh
  · have hsn := sub_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by decide : (6:ℤ)≠0) hr.1))
    rcases hv with hv|hv
    · omega
    · exact ⟨hsn.trans hv,hv⟩
  · have hv0 : 0 ≤ v := by omega
    have hl : 0 ≤ s-v := by omega
    linarith only [hh,h0,mul_le_mul_of_nonneg_right (le_abs_self n) hl,
      mul_nonneg (abs_nonneg n) hv0]

theorem at_origin (hr : Row n U y k s) {v : ℤ}
    (hv : v=shiftX n U y k s ∨ v=shiftY U y k s) :
    (3*main n U y k s-v)^2 ≠ 3^2*value n U y k s := by
  intro hw
  obtain ⟨he,hy⟩ := on_square hr (scaled (by decide : (3:ℤ)≠0) hw)
  have hx := (estimates hr).2
  have hp := mul_nonneg hr.2.2.1.le (sq_nonneg s)
  have hb := shifts n U y k s
  rw [he,←mul_pow] at hw
  rcases equal_shift hw with h|h <;> rcases hv with hv|hv <;> linarith

#print axioms at_infinity
#print axioms at_origin

end ThreeCubesResearch.QuarticPencil
