import Dec30QCFluxRegion

/-! On the small branch a cubic residual controls distance linearly. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


variable {N t y : ℚ}

def errSlope (l m a x t y : ℚ) :=
  l*a^2*x^2-(m+l^2*a*x)*(t+y)-kappa l m*(t^2+t*y+y^2)

theorem Region.slope_small (h : Region l m a N)
    (hx : |x| ≤ rad N) (ht : |t| ≤ rad N) (hy : |y| ≤ rad N) :
    |errSlope l m a x t y| ≤ 1/2 := by
  have sm {c : ℚ} (hc : |c| ≤ rad N) : |c| ≤ 1 := hc.trans h.rad_le
  have sq {c : ℚ} (hc : |c| ≤ rad N) : |c^2| ≤ rad N := by
    rw [sq,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg c) (sm hc)).trans hc
  have hA : |l*a^2*x^2| ≤ N*rad N := by
    rw [abs_mul]
    exact mul_le_mul h.linear (sq hx) (abs_nonneg _) h.pos.le
  have hB : |m+l^2*a*x| ≤ N := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (sm hx))).trans h.quad
  have hC : |(m+l^2*a*x)*(t+y)| ≤ N*(rad N+rad N) := by
    rw [abs_mul]
    exact mul_le_mul hB ((abs_add_le _ _).trans (add_le_add ht hy)) (abs_nonneg _) h.pos.le
  have hD : |kappa l m*(t^2+t*y+y^2)| ≤ N*(rad N+rad N+rad N) := by
    rw [abs_mul]
    apply mul_le_mul h.cube _ (abs_nonneg _) h.pos.le
    apply (abs_add_le _ _).trans
    refine add_le_add ((abs_add_le _ _).trans (add_le_add (sq ht) ?_)) (sq hy)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (sm hy)).trans ht
  unfold errSlope
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add hA hC)) hD).trans
  linarith [h.rad_num]

theorem Region.gap (h : Region l m a N)
    (hx : |x| ≤ rad N) (ht : |t| ≤ rad N) (hy : |y| ≤ rad N) :
    6*|t-y| ≤ |cubic l m (a*x) t 1| + |cubic l m (a*x) y 1| := by
  have eq : cubic l m (a*x) t 1-cubic l m (a*x) y 1 =
      (1-errSlope l m a x t y)*(12*(t-y)) := by
    unfold cubic errSlope kappa
    ring
  have he : 1/2 ≤ |1-errSlope l m a x t y| := by
    have := h.slope_small hx ht hy
    linarith [le_abs_self (errSlope l m a x t y),le_abs_self (1-errSlope l m a x t y)]
  apply le_trans _ (abs_sub _ _)
  rw [eq,abs_mul,abs_mul,abs_of_pos (show (0:ℚ)<12 by norm_num)]
  convert mul_le_mul_of_nonneg_right he
    (mul_nonneg (show (0:ℚ)≤12 by norm_num) (abs_nonneg (t-y))) using 1
  ring

#print axioms Region.slope_small
#print axioms Region.gap

end
end Flux

end ThreeCubesResearch.QC
