import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.ModEq

/-!
A family of primitive integral hits on genuine affine conics.
The conic for a fixed a has coordinates
  P=Y(t)/45, Q=-D(t)/(45*D(a)), R=-(2*X(t)+45)/45
at level 135*D(a)^3. Its ordered triple at t=a is X(a), Y(a), Z(a).
-/

namespace ThreeCubesResearch.FX.Grid.Hit

def D (t : ℤ) := 96*t^4+264*t^3+150*t^2+67*t+9
def X (t : ℤ) := -4608*t^6-4608*t^5-3168*t^4-672*t^3+6*t^2+123*t+4
def Y (t : ℤ) := 1440*t^4+1080*t^3+810*t^2+285*t+60
def Z (t : ℤ) := -45-X t
def N (a : ℤ) := 135*D a^3

theorem conic (t : ℤ) :
    4*((Y t)^3-135*D t^3)=45^3+3*45*(2*X t+45)^2 := by
  unfold X Y D
  ring

theorem hit (a : ℤ) : X a^3+Y a^3+Z a^3=N a := by
  unfold N Z
  apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
  linear_combination conic a

theorem good_five (t : ℤ) : (¬ (5:ℤ) ∣ X t) ∧ (¬ (5:ℤ) ∣ D t) := by
  let u := t%5
  have h : u ≡ t [ZMOD 5] := Int.mod_modEq _ _
  have hx : X u ≡ X t [ZMOD 5] :=
    (((((((h.pow 6).mul_left (-4608)).sub ((h.pow 5).mul_left 4608)).sub
      ((h.pow 4).mul_left 3168)).sub ((h.pow 3).mul_left 672)).add
      ((h.pow 2).mul_left 6)).add (h.mul_left 123)).add_right 4
  have hd : D u ≡ D t [ZMOD 5] :=
    (((((h.pow 4).mul_left 96).add ((h.pow 3).mul_left 264)).add
      ((h.pow 2).mul_left 150)).add (h.mul_left 67)).add_right 9
  rw [← hx.dvd_iff, ← hd.dvd_iff]
  have h0 : 0 ≤ u := by unfold u; omega
  have h1 : u < 5 := by unfold u; omega
  interval_cases u <;> decide

theorem nonzero (a : ℤ) : D a ≠ 0 :=
  fun ha => (good_five a).2 (ha.symm ▸ dvd_zero (5:ℤ))

theorem primitive (a : ℤ) : IsCoprime (X a) (Z a) := by
  have hp : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hq : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hx3 : ¬ (3:ℤ) ∣ X a := by
    unfold X
    omega
  have hc : IsCoprime (X a) ((3:ℤ)^2*5) :=
    (hp.coprime_iff_not_dvd.mpr hx3).symm.pow_right.mul_right
      (hq.coprime_iff_not_dvd.mpr (good_five a).1).symm
  have he : Z a = -(3^2*5)+X a*(-1) := by unfold Z; ring
  rw [he]
  exact hc.neg_right.add_mul_left_right _

theorem cubic_residue (a : ℤ) :
    ((3:ℤ) ∣ a ∧ a^3%9=0) ∨ a^3%9=1 ∨ a^3%9=8 := by
  have h : (a%3 + 3*(a/3))^3 ≡ (a%3)^3 [ZMOD 9] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨-(a%3)^2*(a/3)-3*(a%3)*(a/3)^2-3*(a/3)^3,?_⟩
    ring
  rw [Int.emod_add_mul_ediv] at h
  unfold Int.ModEq at h
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h0|h1|h2
  · rw [h0] at h
    omega
  · rw [h1] at h
    omega
  · rw [h2] at h
    omega

theorem line_obstruction (a b c : ℤ) (he : 2*a^3+b^3=5*c^3) :
    (3:ℤ) ∣ a ∧ (3:ℤ) ∣ b ∧ (3:ℤ) ∣ c := by
  have ha := cubic_residue a
  have hb := cubic_residue b
  have hc := cubic_residue c
  omega

theorem initial : N 0=98415 ∧ X 0=4 ∧ Y 0=60 ∧ Z 0= -49 := by decide

#print axioms conic
#print axioms hit
#print axioms good_five
#print axioms nonzero
#print axioms primitive
#print axioms cubic_residue
#print axioms line_obstruction
#print axioms initial

end ThreeCubesResearch.FX.Grid.Hit
