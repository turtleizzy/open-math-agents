import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A small-root estimate on the shifted cubic in Dec29FXNormHeight. -/
namespace ThreeCubesResearch.FX.NormHeight

private theorem outside {x y z r : ℝ} (r0 : 0 ≤ r)
    (hx : r < x) (hy : r < y) (hz : r < z) :
    (x+y+z)*r^2 < 3*(x*y*z) := by
  have t : ∀ {a b c : ℝ}, r < a → r < b → r < c → a*r^2 < a*b*c := by
    intro a b c ha hb hc
    rw [sq,mul_assoc]
    exact mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right hb.le r0).trans_lt (mul_lt_mul_of_pos_left hc (r0.trans_lt hb)))
      (r0.trans_lt ha)
  linarith only [t hx hy hz,t hy hx hz,t hz hx hy]

theorem small_root {a b c d : ℂ} {r : ℝ}
    (ha : a ≠ 0) (r0 : 0 ≤ r) (fit : 3*‖d‖ ≤ ‖b‖*r^2) :
    ∃ u : ℂ, ‖u‖ ≤ r ∧ a*u^3+b*u^2+c*u+d=0 := by
  let P : Cubic ℂ := ⟨a,b,c,d⟩
  have h : P.a ≠ 0 := ha
  have sp := IsAlgClosed.splits (P.toPoly.map (RingHom.id ℂ))
  obtain ⟨x,y,z,h3⟩ := (Cubic.splits_iff_roots_eq_three h).mp sp
  have B : b = a * -(x+y+z) := Cubic.b_eq_three_roots h h3
  have D : d = a * -(x*y*z) := Cubic.d_eq_three_roots h h3
  have roots : P.roots = {x,y,z} := by
    simpa only [Cubic.map,RingHom.id_apply] using h3
  by_contra! bad
  have bound (u : ℂ) (hu : u ∈ P.roots) : r < ‖u‖ := by
    by_contra! small
    exact bad u small ((Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero h) u).mp hu)
  have t := outside r0 (bound x (by simp [roots])) (bound y (by simp [roots]))
    (bound z (by simp [roots]))
  rw [D,B,norm_mul,norm_neg,norm_mul,norm_mul,norm_mul,norm_neg] at fit
  have total : ‖x+y+z‖ ≤ ‖x‖+‖y‖+‖z‖ := (norm_add_le _ _).trans
    (add_le_add_left (norm_add_le x y) _)
  have e := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right total (sq_nonneg r)) t)
    (norm_pos_iff.mpr ha)
  linarith only [fit,e]

#print axioms small_root
end ThreeCubesResearch.FX.NormHeight
