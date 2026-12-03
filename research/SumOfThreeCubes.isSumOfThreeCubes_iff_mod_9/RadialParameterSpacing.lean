import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Three distinct rational parameters with bounded denominators cannot all
land in a sufficiently thin band on an interval of positive curvature. -/
namespace ThreeCubesResearch.RadialParameterSpacing

open Set

theorem rational_gap (x y : ℚ) {H : ℕ} (xy : x < y) (hx : x.den ≤ H) (hy : y.den ≤ H) :
    1 ≤ ((y : ℝ) - x) * (H : ℝ)^2 := by
  have cross := (Rat.lt_iff x y).mp xy
  have one : (1 : ℤ) ≤ y.num * (x.den : ℤ) - x.num * (y.den : ℤ) := by omega
  have oneR : (1 : ℝ) ≤ (y.num : ℝ) * x.den - (x.num : ℝ) * y.den := by exact_mod_cast one
  have dx : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have dy : (y.den : ℝ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have eqn : ((y : ℝ) - x) * ((x.den : ℝ) * y.den) =
      (y.num : ℝ) * x.den - (x.num : ℝ) * y.den := by
    rw [Rat.cast_def y, Rat.cast_def x]
    field_simp
  have cap : (x.den : ℝ) * y.den ≤ (H : ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hx hy
  have pos : (0 : ℝ) ≤ y - (x:ℝ) := sub_nonneg.mpr (by exact_mod_cast xy.le)
  exact (oneR.trans_eq eqn.symm).trans (mul_le_mul_of_nonneg_left cap pos)

theorem three_hits {f : ℝ → ℝ} {I : Set ℝ} {x y z c δ : ℝ}
    (hf : ConvexOn ℝ I (fun u => f u - c/2*u^2))
    (hx : x ∈ I) (hz : z ∈ I) (xy : x < y) (yz : y < z)
    (fx : |f x| ≤ δ) (fy : |f y| ≤ δ) (fz : |f z| ≤ δ) :
    c * (y-x) * (z-y) ≤ 4*δ := by
  have slopes := hf.slope_mono_adjacent hx hz xy yz
  have adj := (div_le_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr yz)).mp slopes
  have bx : f x - f y ≤ 2*δ := by linarith [(abs_le.mp fx).2, (abs_le.mp fy).1]
  have bz : f z - f y ≤ 2*δ := by linarith [(abs_le.mp fz).2, (abs_le.mp fy).1]
  have h1 := mul_le_mul_of_nonneg_right bx (sub_nonneg.mpr yz.le)
  have h2 := mul_le_mul_of_nonneg_right bz (sub_nonneg.mpr xy.le)
  have scaled : (c*(y-x)*(z-y))*(z-x) ≤ (4*δ)*(z-x) := by
    nlinarith only [adj,h1,h2]
  exact le_of_mul_le_mul_right scaled (sub_pos.mpr (xy.trans yz))

theorem positive_curvature {I : Set ℝ} (conv : Convex ℝ I) {f f' f'' : ℝ → ℝ} {c : ℝ}
    (cont : ContinuousOn f I)
    (d1 : ∀ x ∈ interior I, HasDerivWithinAt f (f' x) (interior I) x)
    (d2 : ∀ x ∈ interior I, HasDerivWithinAt f' (f'' x) (interior I) x)
    (hc : ∀ x ∈ interior I, c ≤ f'' x) :
    ConvexOn ℝ I (fun u => f u - c/2*u^2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg conv
    (cont.sub (continuousOn_const.mul (continuousOn_id.pow 2)))
    (f' := fun x => f' x - c*x) (f'' := fun x => f'' x - c)
  · intro x hx
    have dq : HasDerivAt (fun u : ℝ => c/2*u^2) (c*x) x := by
      have scalar : c/2 * ((2:ℝ)*x^(2-1)) = c*x := by ring
      rw [← scalar]
      exact (hasDerivAt_pow 2 x).const_mul (c/2)
    exact (d1 x hx).sub dq.hasDerivWithinAt
  · intro x hx
    exact (d2 x hx).sub (hasDerivAt_const_mul c).hasDerivWithinAt
  · intro x hx
    exact sub_nonneg.mpr (hc x hx)

theorem three_rational_hits {f : ℝ → ℝ} {I : Set ℝ} {x y z : ℚ} {H : ℕ} {c δ : ℝ}
    (hc : 0 ≤ c) (hf : ConvexOn ℝ I (fun u => f u - c/2*u^2))
    (hx : (x : ℝ) ∈ I) (hz : (z : ℝ) ∈ I) (xy : x < y) (yz : y < z)
    (dx : x.den ≤ H) (dy : y.den ≤ H) (dz : z.den ≤ H)
    (fx : |f x| ≤ δ) (fy : |f y| ≤ δ) (fz : |f z| ≤ δ) : c ≤ 4*δ*(H:ℝ)^4 := by
  have g1 := rational_gap x y xy dx dy
  have g2 := rational_gap y z yz dy dz
  have g := mul_le_mul g1 g2 (by norm_num) (by linarith)
  have prod : (1:ℝ) ≤ ((y:ℝ)-x)*((z:ℝ)-y)*(H:ℝ)^4 := by nlinarith only [g]
  have h := three_hits hf hx hz (by exact_mod_cast xy) (by exact_mod_cast yz) fx fy fz
  have upper := mul_le_mul_of_nonneg_right h (show 0 ≤ (H:ℝ)^4 by positivity)
  have lower := mul_le_mul_of_nonneg_left prod hc
  nlinarith only [upper,lower]

#print axioms rational_gap
#print axioms positive_curvature
#print axioms three_rational_hits
end ThreeCubesResearch.RadialParameterSpacing
