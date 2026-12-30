import Dec30IXHallIntegral

/-! The square test and the actual signed triple produced by the row. -/
namespace ThreeCubesResearch.IX.Hall

set_option maxHeartbeats 1200000

variable {n b w t x H j : ℤ}

theorem Row.form (h : Row n b w t x H j) :
    4*x^3 + (w^2)^3 + 3*w^2*H^2 = 4*n + 12*w^2*j := by
  have h₁ : 27*x^3 = -b^6 * Q t ^ 3 := by
    rw [show 27*x^3 = (3*x)^3 by ring, h.third];ring
  have h₂ : 81*w^2*H^2 = b^6 * P t ^ 2 := by
    rw [show 81*w^2*H^2 = (9*w*H)^2 by ring,h.diff];ring
  rw [h.shift]
  apply mul_left_cancel₀ (by decide : (27:ℤ) ≠ 0)
  linear_combination 4*h₁ + h₂ - b^6 * hall t

theorem Row.test (h : Row n b w t x H j) :
    3*w^2*(H^2-4*j) = 4*(n-x^3) - (w^2)^3 := by
  linear_combination h.form

theorem Row.present (h : Row n b w t x H j) (hw : w ≡ 1 [ZMOD 6]) :
    (H^2 - 4*j ≡ (w^2)^2 [ZMOD 4]) ∧
    ∃ y z : ℤ, y+z=w^2 ∧ y-z=H ∧ x^3+y^3+z^3=n+3*w^2*j := by
  have h2 : w^2 ≡ 1 [ZMOD 2] := ((hw.of_dvd (by decide : (2:ℤ) ∣ 6)).pow 2).trans
    (by decide)
  obtain ⟨y,hy⟩ := (h2.trans h.odd.symm).dvd
  let z := -y
  have e : H-w^2 = 2*y := hy
  constructor
  · exact Int.modEq_iff_dvd.mpr ⟨j-y*w^2-y^2,by rw [show H=w^2+2*y by omega];ring⟩
  · refine ⟨w^2+y,z,by unfold z;ring,by unfold z;omega,?_⟩
    have a := h.form
    rw [show H=w^2+2*y by omega] at a
    unfold z
    apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination a

#print axioms Row.form
#print axioms Row.present

end ThreeCubesResearch.IX.Hall
