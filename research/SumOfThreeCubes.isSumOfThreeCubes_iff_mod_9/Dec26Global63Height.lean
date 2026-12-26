import Mathlib.Tactic
import Mathlib.Data.Rat.Lemmas

/-! Arithmetic in the uniform height argument. The geometric and counting
estimates in the companion note are external. -/

namespace ThreeCubesResearch.Global63

theorem companion_bound {n x y z B : ℤ}
    (hz : |z| ≤ B) (hn : n ≠ z^3) (h : n = x^3+y^3+z^3) :
    x^2 ≤ 2*(|n|+B^3) := by
  let q := x^2-x*y+y^2
  have hq : 0 ≤ q := by dsimp [q]; nlinarith [sq_nonneg (x-y)]
  have hxy : x+y ≠ 0 := by
    intro he
    apply hn
    rw [h, show x = -y by linarith]
    ring
  have hle : q ≤ |n-z^3| := by
    rw [show n-z^3 = (x+y)*q by dsimp [q]; rw [h]; ring, abs_mul, abs_of_nonneg hq]
    exact le_mul_of_one_le_left hq (by have := abs_pos.mpr hxy; omega)
  have hsum : |n-z^3| ≤ |n|+B^3 := by
    refine (abs_sub _ _).trans (add_le_add_right ?_ _)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hz _
  dsimp [q] at hle
  nlinarith [sq_nonneg (x-y)]

/-- A scalar clears a rational parameter exactly when it clears its denominator. -/
theorem clears_iff (k : ℤ) (q : ℚ) :
    (∃ x : ℤ, (k : ℚ)*q = x) ↔ (q.den : ℤ) ∣ k := by
  constructor
  · rintro ⟨x,hx⟩
    by_cases hk : k = 0
    · simp [hk]
    have eq : Rat.divInt x k = q := by
      rw [Rat.divInt_eq_div, div_eq_iff (by exact_mod_cast hk : (k : ℚ) ≠ 0)]
      rw [← hx, mul_comm]
    simpa only [eq] using Rat.den_dvd x k
  · rintro ⟨d,rfl⟩
    refine ⟨d*q.num, ?_⟩
    push_cast
    calc
      _ = d * ((q.den : ℚ) * q) := by ring
      _ = _ := by rw [Rat.den_mul_eq_num]

/-- Integrality at all three entries of the quartic reduces to the first entry. -/
theorem quartic_integral_iff (m : ℤ) (t : ℚ) :
    (∃ x y z : ℤ, (9*m:ℚ)*t^4 = x ∧ 3*m*t - 9*m*t^4 = y ∧
      m - 9*m*t^3 = (z : ℚ)) ↔
        (t.den : ℤ)^4 ∣ 9*m := by
  have clear (j : ℕ) (d : ℤ) :
      (∃ a : ℤ, (d : ℚ)*t^j = a) ↔ (t.den : ℤ)^j ∣ d := by
    rw [clears_iff, Rat.den_pow, Nat.cast_pow]
  constructor
  · rintro ⟨x,_,_,hx,_,_⟩
    exact (clear 4 (9*m)).mp ⟨x, by push_cast; exact hx⟩
  · intro h
    have h₃ := (pow_dvd_pow (t.den : ℤ) (by decide : 3 ≤ 4)).trans h
    have h₁ : (t.den : ℤ)^1 ∣ 3*m := by
      rw [pow_one, ← Int.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)]
      refine (pow_dvd_pow (t.den : ℤ) (by decide : 2 ≤ 4)).trans (h.trans ?_)
      exact ⟨m, by ring⟩
    obtain ⟨x,hx⟩ := (clear 4 _).mpr h
    obtain ⟨s,hs⟩ := (clear 1 _).mpr h₁
    obtain ⟨v,hv⟩ := (clear 3 _).mpr h₃
    push_cast at hx hs hv
    rw [pow_one] at hs
    exact ⟨x,s-x,m-v,hx,by push_cast; rw [hs,hx],by push_cast; rw [hv]⟩

theorem quartic_level (m t : ℚ) :
    (9*m*t^4)^3 + (3*m*t-9*m*t^4)^3 + (m-9*m*t^3)^3 = m^3 := by ring

theorem quartic_positive_iff {m t : ℚ} (hm : 0 < m) :
    (0 < 9*m*t^4 ∧ 0 < 3*m*t-9*m*t^4 ∧ 0 < m-9*m*t^3) ↔
      (0 < t ∧ 9*t^3 < 1) := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    constructor
    · by_contra! h
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le h]
    · exact lt_of_mul_lt_mul_left (by nlinarith : m*(9*t^3) < m*1) hm.le
  · rintro ⟨ht,h⟩
    refine ⟨by positivity, ?_, ?_⟩
    · rw [show 3*m*t-9*m*t^4 = m*t*(3-9*t^3) by ring]
      exact mul_pos (by positivity) (by linarith)
    · rw [show m-9*m*t^3 = m*(1-9*t^3) by ring]
      exact mul_pos hm (by linarith)

/-- The progression attaining the largest possible leading constant. -/
theorem extremal_triples {u j : ℤ} (hu : 0 < u) (hj : 0 < j) (h : j^3 < 3*u^3) :
    0 < j^4 ∧ 0 < 9*u^3*j-j^4 ∧ 0 < 9*u^4-3*u*j^3 ∧
    (j^4)^3 + (9*u^3*j-j^4)^3 + (9*u^4-3*u*j^3)^3 = 729*u^12 := by
  refine ⟨by positivity, ?_, ?_, by ring⟩
  · rw [show 9*u^3*j-j^4 = (9*u^3-j^3)*j by ring]
    exact mul_pos (by nlinarith [show 0 < u^3 by positivity]) hj
  · rw [show 9*u^4-3*u*j^3 = 3*u*(3*u^3-j^3) by ring]
    exact mul_pos (by positivity) (by linarith)

end ThreeCubesResearch.Global63
