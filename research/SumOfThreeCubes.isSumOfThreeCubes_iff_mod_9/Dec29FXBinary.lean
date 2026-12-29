import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Binary cubic attached to a pair. Its discriminant is 81 d (d^3 - 4n).
A rational root forces a square divisor of d^3 - 4n satisfying a second
divisibility relation in the opposite direction.
-/

namespace ThreeCubesResearch.FX.Binary

def disc (a b c e : ℤ) : ℤ :=
  b^2*c^2 - 4*a*c^3 - 4*b^3*e - 27*a^2*e^2 + 18*a*b*c*e

def delta (d n : ℤ) : ℤ := d*(d^3 - 4*n)

theorem pair (x y z : ℤ) :
    4*(x^3 + y^3 + z^3) = (x+y)^3 + 3*(x+y)*(x-y)^2 - 4*(-z)^3 := by
  ring

theorem discriminant (d v w n : ℤ) :
    disc (3*d) 0 (-3*w) v - 81*delta d n =
      81*d*(4*n - (d^3 + 3*d*v^2 - 4*w^3)) := by
  unfold disc delta
  ring

theorem disc_iff {d v w n : ℤ} (hd : d ≠ 0) :
    disc (3*d) 0 (-3*w) v = 81*delta d n ↔
      4*n = d^3 + 3*d*v^2 - 4*w^3 := by
  rw [← sub_eq_zero, discriminant, mul_eq_zero, sub_eq_zero]
  simp [hd]

theorem root_integral {d v w : ℤ} (hd : d ≠ 0) {r : ℚ}
    (hr : 3*d*r^3 - 3*w*r + v = 0) :
    ∃ s : ℤ, (s:ℚ) = 3*d*r^2 ∧ s*(3*w-s)^2 = 3*d*v^2 := by
  have hr0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hden : (3:ℚ)*d*r.den ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by decide) (by exact_mod_cast hd)) hr0
  have he : r^3 = Rat.divInt (3*w*r.num - v*r.den) (3*d*r.den) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_div_iff hden, ← Rat.mul_den_eq_num]
    linear_combination (r.den:ℚ)*hr
  have hv := Rat.den_dvd (3*w*r.num - v*r.den) (3*d*r.den)
  rw [← he, Rat.den_pow, Nat.cast_pow, pow_succ, mul_dvd_mul_iff_right
    (show (r.den:ℤ) ≠ 0 by exact_mod_cast r.den_ne_zero)] at hv
  obtain ⟨k,hk⟩ := hv
  have hk' : (3:ℚ)*d = (r.den:ℚ)^2*k := by exact_mod_cast hk
  let s := k*r.num^2
  have hs : (s:ℚ) = 3*d*r^2 := by
    unfold s
    push_cast
    rw [hk', ← Rat.mul_den_eq_num]
    ring
  refine ⟨s,hs,?_⟩
  have ht : (v:ℚ) = r*(3*w-s) := by
    rw [hs]
    linear_combination hr
  have hq : (s:ℚ)*(3*w-s)^2 = 3*d*v^2 := by
    rw [ht, mul_pow, ← mul_assoc, hs]
  exact_mod_cast hq

theorem obstruction {d v w n s : ℤ}
    (h : 4*n = d^3 + 3*d*v^2 - 4*w^3)
    (hs : s*(3*w-s)^2 = 3*d*v^2) :
    (w-s)^2 ∣ d^3 - 4*n ∧
    d ∣ 4*(n+(w-s)^3)*(8*n-(w-s)^3)^2 := by
  have hd : d^3 - 4*n = (w-s)^2 * (4*(w-s)+3*s) := by
    rw [h, ← hs]
    ring
  refine ⟨⟨_,hd⟩,?_⟩
  let u := w-s
  let t := 3*w-s
  have a : 4*(n+u^3) = d^3 - 3*u^2*s := by
    unfold u
    linear_combination -hd
  have b : 8*n-u^3 = 2*d^3 - 3*u^2*t := by
    unfold u t
    linear_combination -2*hd
  change d ∣ 4*(n+u^3)*(8*n-u^3)^2
  rw [a,b]
  refine ⟨d^2*(2*d^3-3*u^2*t)^2 - 12*d^2*u^2*s*(d^3-3*u^2*t) -
    81*u^6*v^2,?_⟩
  have hc : s*t^2 = 3*d*v^2 := hs
  linear_combination -27*u^6*hc

theorem reducible_obstruction {d v w n : ℤ} (hd : d ≠ 0)
    (h : 4*n = d^3 + 3*d*v^2 - 4*w^3)
    {r : ℚ} (hr : 3*d*r^3 - 3*w*r + v = 0) :
    ∃ u : ℤ, u^2 ∣ d^3 - 4*n ∧ d ∣ 4*(n+u^3)*(8*n-u^3)^2 := by
  obtain ⟨s,_,hs⟩ := root_integral hd hr
  exact ⟨w-s,obstruction h hs⟩

#print axioms pair
#print axioms discriminant
#print axioms disc_iff
#print axioms root_integral
#print axioms obstruction
#print axioms reducible_obstruction

end ThreeCubesResearch.FX.Binary
