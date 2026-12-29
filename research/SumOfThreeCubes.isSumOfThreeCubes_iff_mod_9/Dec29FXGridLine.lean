import Dec29FXGridEigen
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

/-!
Elementary scalar identities for lines on the conjugacy variety.
The necessity calculation uses the real and imaginary parts of a,b
in Q(sqrt(-3)). The remaining statements verify the tangent construction.
-/

namespace ThreeCubesResearch.FX.Grid

theorem real_parts_zero {n a b c d u v : ℚ}
    (hn : ∀ r : ℚ, n*r^3 ≠ 1) (hh : u ≠ 0 ∨ v ≠ 0)
    (h : a*d+b*c=0) (h₁ : u*c+v*a=0)
    (h₂ : u*(a^2+3*b^2)+n*v*(c^2+3*d^2)=0)
    (hn0 : n ≠ 0) :
    a=0 ∧ c=0 := by
  by_cases ha : a=0
  · refine ⟨ha,?_⟩
    by_contra hc
    have hu : u=0 := (mul_eq_zero.mp (show u*c=0 by rw [ha] at h₁; simpa using h₁)).resolve_right hc
    have hv : v ≠ 0 := hh.resolve_left (by simp [hu])
    have hp : c^2+3*d^2 ≠ 0 := by
      have := sq_pos_of_ne_zero hc
      have := sq_nonneg d
      intro he
      linarith
    rw [hu,zero_mul,zero_add] at h₂
    exact mul_ne_zero (mul_ne_zero hn0 hv) hp h₂
  let r := c/a
  have hca : c = r*a := (div_mul_cancel₀ _ ha).symm
  have hdb : d = -r*b := by
    apply mul_left_cancel₀ ha
    rw [hca] at h
    linear_combination h
  have hvr : v = -u*r := by
    apply mul_right_cancel₀ ha
    rw [hca] at h₁
    linear_combination h₁
  have hu : u ≠ 0 := by
    intro h0
    rw [h0] at hvr
    simp at hvr
    exact (hh.resolve_left (by simp [h0])) hvr
  have hp : a^2+3*b^2 ≠ 0 := by
    have := sq_pos_of_ne_zero ha
    have := sq_nonneg b
    intro he
    linarith
  have he : (u*(a^2+3*b^2))*(1-n*r^3)=0 := by
    rw [hca,hdb,hvr] at h₂
    linear_combination h₂
  exact False.elim (hn r (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hu hp))).symm)

theorem tangent_cubic {r w : ℚ} (hr : 1+r=2*w^3) :
    2*(-(1-r)*w)^3+(1+2*r)^3 = r*(2+r)^3 := by
  linear_combination (1-r)^3*hr

theorem tangent_line {r w : ℚ} (hr : 1+r=2*w^3) :
    2*w^2*(-(1-r)*w)+(1+2*r) = r*(2+r) := by
  linear_combination (1-r)*hr

theorem tangent_product {R : Type*} [CommRing R] {theta n : R} (h : theta^3=n) (c : R) :
    (theta^2-n*c^2*theta)*(theta-c*theta^2)^2 =
      n*((1+2*n*c^3)*theta-c*(2+n*c^3)*theta^2) := by
  linear_combination
    (theta-2*c*theta^2+c^2*(theta^3+n)-n*c^2+2*n*c^3*theta-n*c^4*theta^2)*h

#print axioms real_parts_zero
#print axioms tangent_cubic
#print axioms tangent_line
#print axioms tangent_product

end ThreeCubesResearch.FX.Grid
