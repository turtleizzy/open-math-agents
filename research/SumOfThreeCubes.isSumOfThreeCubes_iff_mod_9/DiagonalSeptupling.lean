import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-! An integral polynomial map of a diagonal cubic of degree 49. At a coordinate
hyperplane the multiplier of the vanishing coordinate is seven times a unit. -/

namespace ThreeCubesResearch.DiagonalSeptupling

def factor {R : Type*} [CommRing R] (x y : R) : R :=
  x^8+49*x^7*y-686*x^6*y^2+1519*x^5*y^3-3626*x^4*y^4+
    12964*x^3*y^5-2681*x^2*y^6-986*x*y^7+7*y^8

@[simp] theorem factor_right_zero {R : Type*} [CommRing R] (x : R) :
    factor x 0=x^8 := by simp [factor]

@[simp] theorem factor_left_zero {R : Type*} [CommRing R] (y : R) :
    factor 0 y=7*y^8 := by simp [factor]

@[simp, norm_cast] theorem cast_factor (p : ℕ) (x y : ℤ) :
    ((factor x y : ℤ) : ZMod p)=factor (x:ZMod p) (y:ZMod p) := by simp [factor]

set_option maxHeartbeats 2000000 in
theorem identity (a b c : ℤ) (h : a+b+c=0) :
    a*(factor (a^2) (b*c))^3+b*(factor (b^2) (c*a))^3+c*(factor (c^2) (a*b))^3=0 := by
  have hc : c=-(a+b) := by linear_combination h
  rw [hc]
  unfold factor
  ring

theorem maps_cubic (m n u v d : ℤ) (h : m*u^3+v^3=n*d^3) :
    let a := m*u^3
    let b := v^3
    let c := -n*d^3
    m*(u*factor (a^2) (b*c))^3+(v*factor (b^2) (c*a))^3=(n*(d*factor (c^2) (a*b))^3) := by
  dsimp only
  have eq := identity (m*u^3) (v^3) (-n*d^3) (by linear_combination h)
  simp only [mul_pow] at eq ⊢
  linear_combination eq

/-- At a coordinate hyperplane the two other coordinate multipliers are units.
The multiplier of the vanishing coordinate is a unit precisely away from 7. -/
theorem boundary {p : ℕ} [Fact p.Prime] {a b c : ℤ}
    (ha : ¬(p:ℤ)∣a) (hb : ¬(p:ℤ)∣b) (hc : (p:ℤ)∣c) :
    ¬(p:ℤ)∣factor (a^2) (b*c) ∧ ¬(p:ℤ)∣factor (b^2) (c*a) ∧
      ((p:ℤ)∣factor (c^2) (a*b) ↔ (p:ℤ)∣7) := by
  have an := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).not.mpr ha
  have bn := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).not.mpr hb
  have cz := (ZMod.intCast_zmod_eq_zero_iff_dvd c p).2 hc
  refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mp ?_,?_⟩
  · push_cast
    simp [cz,an]
  · push_cast
    simp [cz,bn]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp [cz,an,bn]

#print axioms maps_cubic
#print axioms boundary
end ThreeCubesResearch.DiagonalSeptupling
