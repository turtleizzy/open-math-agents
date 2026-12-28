import Dec28RelativeGrowth
import Dec28RelativeDilate

/-! The two required inequalities along the two-parameter substitution. -/
namespace ThreeCubesResearch.CubicBalance

open Dickson (Lead)
open Filter CRSplit

variable {n a b c u v L : ℤ} {k : ℕ → ℤ}

theorem high_eventually (p : 0<a) (q : 0<v) (hn : n≠0) (h : Lead 2 k a) (L : ℤ) :
    ∀ᶠ i in atTop, L*(rawC n (k i))^2 < (rawD n (k i))^2*normSix n (v*i) := by
  obtain ⟨c,d⟩ := raw_growth n h
  have sm := lag ((c.pow 2).scale L) (by decide : 2≠0)
  have lg := (d.pow 2).mul (norm_growth n v)
  have eq := lg.sub sm
  have e : 0<(4*a^3)^2*(27*n^2*v^6)-0 := by rw [sub_zero];positivity
  filter_upwards [beyond eq (by decide) e 0] with i hi
  exact sub_pos.mp hi

theorem close_eventually (p : 0<a) (h : Lead 2 k a)
    (r : Near L (3456*n^2*v^6) (a^3)) :
    ∀ᶠ i in atTop, Near L ((rawD n (k i))^3*normSix n (v*i)*2) ((rawC n (k i))^3) := by
  obtain ⟨c,d⟩ := raw_growth n h
  have lg := ((d.pow 3).mul (norm_growth n v)).mul (Lead.const 2)
  refine near_of_lead lg (c.pow 3) (by decide) ?_
  rw [show (4*a^3)^3*(27*n^2*v^6)*2=a^9*(3456*n^2*v^6) by ring,
    show (a^4)^3=a^9*a^3 by ring]
  exact r.scale (by positivity)

theorem multiple_in {P : ℕ → Prop} {J : ℤ} (e : ∀ᶠ i in atTop, P i) (nj : J≠0) :
    ∃ i : ℕ, J∣(i:ℤ) ∧ P i := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp e
  refine ⟨j*J.natAbs,?_,hj _ (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr nj))⟩
  rw [Nat.cast_mul,Int.natCast_natAbs]
  apply dvd_mul_of_dvd_right
  rcases le_total 0 J with z|z
  · rw [abs_of_nonneg z]
  rw [abs_of_nonpos z]
  exact dvd_neg.mpr dvd_rfl

#print axioms high_eventually
#print axioms close_eventually

end ThreeCubesResearch.CubicBalance
