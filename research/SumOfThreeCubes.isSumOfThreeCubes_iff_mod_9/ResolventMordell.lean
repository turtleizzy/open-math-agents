import CommonRadicand
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! The pair-sum square class gives a point on a fixed quadratic twist.
At target 114 its abscissa is incompatible with two- and three-torsion. -/
namespace ThreeCubesResearch.ResolventMordell

open CommonRadicand

/-- The two coordinates on the rational quadratic twist of the Mordell curve. -/
theorem twist_point {n d D t : ℚ} (hn : n≠0) (hd : d≠0) (hD : D≠0)
    (rel : d*(d^3-4*n)=D*t^2) :
    (4*n*D^2*t/d^2)^2=(-4*n*D/d)^3+(4*n)^2*D^3 := by
  field_simp
  linear_combination -rel

/-- An equivalent two-cube point over the companion quadratic field. -/
theorem two_cubes {K : Type*} [Field K] [CharZero K] {n d v : K} (hd : d≠0)
    (rel : v^2= -3*d*(d^3-4*n)) :
    ((3*d^2+v)/(6*d))^3+((3*d^2-v)/(6*d))^3=n := by
  field_simp
  linear_combination 18*d^2*rel

private theorem not_cube {k : ℤ} {a : ℤ} (lo : a^3<k) (hi : k<(a+1)^3) (t : ℚ) :
    t^3≠k := by
  intro h
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (K:=ℚ) (R:=ℤ)
    (by decide : 0<3) (show IsIntegral ℤ (t^3) by rw [h]; exact isIntegral_algebraMap)
  change (b:ℚ)=t at hb
  rw [←hb] at h
  have hb' : b^3=k := by exact_mod_cast h
  by_cases e : b≤a
  · exact (not_lt_of_ge ((show Odd 3 by decide).strictMono_pow.monotone e)) (hb' ▸ lo)
  · have e' : a+1≤b := by omega
    have l := (show Odd 3 by decide).strictMono_pow.monotone e'
    omega

/-- On the rational twist at 114 a point cannot have ordinate zero. -/
theorem no_two {D X : ℚ} (hD : D≠0) : X^3+(456:ℚ)^2*D^3≠0 := by
  intro h
  apply not_cube (k:=456^2) (a:=59) (by decide) (by decide) (-X/D)
  push_cast
  field_simp
  linear_combination -h

/-- The nonzero roots of the three-division polynomial are absent. -/
theorem no_three {D X : ℚ} (hD : D≠0) (hX : X≠0) :
    3*X*(X^3+4*(456:ℚ)^2*D^3)≠0 := by
  intro h
  have hz := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hX)
  apply not_cube (k:=4*456^2) (a:=94) (by decide) (by decide) (-X/D)
  push_cast
  field_simp
  linear_combination -hz

#print axioms twist_point
#print axioms two_cubes
#print axioms no_two
#print axioms no_three
end ThreeCubesResearch.ResolventMordell
