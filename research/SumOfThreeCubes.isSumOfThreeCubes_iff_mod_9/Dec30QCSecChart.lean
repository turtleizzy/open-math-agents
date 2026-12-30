import Dec30QCSecUnit
import Dec30QCSecClean

/-! The full rational quintic at a normalized generic level has a single degree-nine root test. -/
namespace ThreeCubesResearch.QC

open SecantMap Rotate

set_option maxHeartbeats 610000

theorem at_chart {n x y u z : ℚ} (hn : ∀ r : ℚ, r^3 ≠ n) (hz : z ≠ 0) :
    let a := -z⁻¹
    ImageAt n (x+y) (x-y) u z ↔
      ∃ b : ℚ, den b (n*a^3) ≠ 0 ∧
        x=left b (n*a^3)/(a*den b (n*a^3)) ∧
        y=right b (n*a^3)/(a*den b (n*a^3)) ∧
        u=third b (n*a^3)/(a*den b (n*a^3)) := by
  intro a
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
  have haz : a*z = -1 := by unfold a;field_simp
  constructor
  · intro h
    have e := image_scale h a
    rw [haz,mul_comm (a^3) n] at e
    have ht : n*a^3 ≠ 0 := mul_ne_zero (by simpa [ne_comm] using hn 0) (pow_ne_zero 3 ha)
    have hm : n*a^3*z^3 = -n := by rw [mul_assoc,← mul_pow,haz]; ring
    have e₁ : n*a^3 ≠ 1 := by
      intro h₀
      rw [h₀] at hm
      exact hn (-z) (by linarith)
    have e₂ : n*a^3 ≠ -1 := by
      intro h₀
      rw [h₀] at hm
      exact hn z (by linarith)
    obtain ⟨b,hb,hs,hd,hu⟩ := unit_chart ht e₁ e₂ e
    refine ⟨b,hb,(eq_div_iff (mul_ne_zero ha hb)).mpr ?_,
      (eq_div_iff (mul_ne_zero ha hb)).mpr ?_,(eq_div_iff (mul_ne_zero ha hb)).mpr ?_⟩
    · linear_combination (hs+hd)/2
    · linear_combination (hs-hd)/2
    · linear_combination hu
  rintro ⟨b,hb,rfl,rfl,rfl⟩
  have e := scaled_quintic (n:=n) ha hb
  dsimp only at e
  rwa [show -a⁻¹=z by unfold a;simp] at e

theorem chart_iff {n x y u : ℤ} (hv : Normal n) (hn : ∀ r : ℚ, r^3 ≠ n)
    (hd : ∀ r : ℚ, 2*r^3 ≠ n) (h : x^3+y^3+u^3=n) :
    (∃ a b : ℚ, a≠0 ∧ den b (n*a^3)≠0 ∧
      (x:ℚ)=left b (n*a^3)/(a*den b (n*a^3)) ∧
      (y:ℚ)=right b (n*a^3)/(a*den b (n*a^3)) ∧
      (u:ℚ)=third b (n*a^3)/(a*den b (n*a^3))) ↔
    ∃ z : ℚ, fiber (n:ℚ) (x+y) (x-y) u z = 0 := by
  have ht (z : ℚ) :
      ImageAt n (x+y) (x-y) u z ↔ fiber (n:ℚ) (x+y) (x-y) u z = 0 := by
    have hs : (↑(x+y):ℚ)^3+3*↑(x+y)*(x-y:ℚ)^2+4*(u:ℚ)^3=4*n := by
      have e : (x:ℚ)^3+(y:ℚ)^3+(u:ℚ)^3=n := by exact_mod_cast h
      push_cast
      linear_combination 4*e
    have hi := fiber_generic (z:=z) hv hn hd hs
    push_cast at hi
    exact hi
  constructor
  · rintro ⟨a,b,ha,hb,hx,hy,hu⟩
    refine ⟨-a⁻¹,(ht _).mp ?_⟩
    rw [hx,hy,hu]
    exact scaled_quintic (n:=n) ha hb
  rintro ⟨z,hz⟩
  have h₀ : z ≠ 0 := by
    intro e
    rw [e] at hz
    have hn' : (n:ℚ) ≠ 0 := by simpa [ne_comm] using hn 0
    apply hd (((x:ℚ)+y)/2)
    apply mul_left_cancel₀ (pow_ne_zero 3 hn')
    unfold fiber at hz
    linear_combination -hz/8
  obtain ⟨b,hb⟩ := (at_chart hn h₀).mp ((ht z).mpr hz)
  exact ⟨-z⁻¹,b,neg_ne_zero.mpr (inv_ne_zero h₀),hb⟩

#print axioms at_chart
#print axioms chart_iff

end ThreeCubesResearch.QC
