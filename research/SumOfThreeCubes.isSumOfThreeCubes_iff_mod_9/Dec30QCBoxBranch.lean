import Dec30QCBoxQuartic

/-! Ruling out the normalized branch from the quartic exclusion. -/
namespace ThreeCubesResearch.QC

namespace Box

set_option maxHeartbeats 550000

theorem exclude {m n u v g : ℚ} (hm : m ≠ 0) (hu : u ≠ 0)
    (hv : v = (u-g)*g) (he : m-n = u*v)
    (h : u^6-2*u^4*v-8*u^2*v^2+27*m*u*v-27*m^2 = 0) :
    n = 0 ∨ m+n = 0 := by
  let r := (2*g-u)/(3*u)
  have hr : 9*u^2*r^2 = u^2-4*v := by
    unfold r
    rw [hv]
    field_simp
    ring
  have h₀ : 54*r^2*(1-3*r^2)*u^6-27*(9*r^2-1)*u^3*m-108*m^2=0 := by
    linear_combination 4*h - u*(27*m+18*r^2*u^3-4*u^3-8*u*v)*hr
  have hq : 2*r^2*(1-3*r^2)*(-u^3/m)^2+(9*r^2-1)*(-u^3/m)-4=0 := by
    field_simp
    linear_combination h₀/27
  rcases quadratic hq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left
    rw [h₁] at hr
    have hx := (div_eq_iff hm).mp h₂
    linear_combination -he + (hx-u*hr)/4
  · right
    rw [h₁] at hr
    have hx := (div_eq_iff hm).mp h₂
    linear_combination -he - (u*hr+8*hx)/4

#print axioms exclude

end Box

end ThreeCubesResearch.QC
