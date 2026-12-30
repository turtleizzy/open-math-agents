import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two integral points on Mordell curves and the reduced denominators after doubling. -/

namespace ThreeCubesResearch.ICN.Diagonal

def mark (k x y : ℤ) := y * (y + k) = x ^ 3

def doubleFract (k x y r s : ℤ) :=
  r * (2 * y + k) ^ 2 = s * x * (x ^ 3 - 2 * k ^ 2)

theorem double_eq {k x y : ℤ} (h : mark k x y) :
    (2 * y + k) ^ 2 = 4 * x ^ 3 + k ^ 2 ∧
      (3 * x ^ 2) ^ 2 - 2 * x * (2 * y + k) ^ 2 = x * (x ^ 3 - 2 * k ^ 2) := by
  unfold mark at h
  constructor
  · linear_combination 4 * h
  · linear_combination -8 * x * h

theorem marks {n m u v z d : ℤ} (e : u ^ 3 + v ^ 3 = m) (f : z ^ 3 + m = n * d ^ 3) :
    mark m (-(u * v)) (-(u ^ 3)) ∧ mark (n * m) (n * z * d) (n * z ^ 3) := by
  unfold mark
  constructor
  · linear_combination u ^ 3 * e
  · linear_combination n ^ 2 * z ^ 3 * f

theorem double_denominator {a b c x r s : ℤ} (ha : a ≠ 0)
    (e : x ^ 3 = a ^ 2 * b * c) (hab : a ∣ b) (hbc : IsCoprime b c)
    (h : doubleFract (a * (b - c)) x (a * c) r s) :
    (b + c) ^ 2 ∣ 9 * s := by
  have hb : IsCoprime b (b + c) := by
    simpa [add_comm] using hbc.add_mul_left_right 1
  have hc : IsCoprime c (b + c) := by
    simpa using hbc.symm.add_mul_left_right 1
  have hax : IsCoprime a (b + c) := hb.of_isCoprime_of_dvd_left hab
  have hx : IsCoprime x (b + c) := by
    apply (IsCoprime.pow_left_iff (by decide : 0 < 3)).mp
    rw [e]
    exact (hax.pow_left.mul_left hb).mul_left hc
  apply ((hx.mul_left hb).mul_left hc).symm.pow_left.dvd_of_dvd_mul_left
  refine ⟨r + 2 * s * x, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  unfold doubleFract at h
  linear_combination -h - s * x * e

theorem first_denominator {u v m r s : ℤ}
    (e : u ^ 3 + v ^ 3 = m) (hc : IsCoprime u v)
    (h : doubleFract m (-(u*v)) (-(u^3)) r s) :
    (v ^ 3 - u ^ 3) ^ 2 ∣ 9 * s := by
  rw [sub_eq_add_neg]
  refine double_denominator (a:=1) (x:= -(u*v)) (r:=r) one_ne_zero ?_
    (one_dvd _) hc.symm.pow.neg_right ?_
  · ring
  · rw [one_mul,one_mul,sub_neg_eq_add,add_comm _ (u^3),e]
    exact h

theorem second_denominator {n m z d r s : ℤ}
    (e : z ^ 3 + m = n * d ^ 3) (hn : n ≠ 0) (hc : IsCoprime z (n * d))
    (h : doubleFract (n*m) (n*z*d) (n*z^3) r s) :
    (z ^ 3 + n * d ^ 3) ^ 2 ∣ 9 * s := by
  rw [add_comm]
  have hzd := hc.of_mul_right_right
  have hzn := hc.of_mul_right_left
  refine double_denominator (a:=n) (x:=n*z*d) (r:=r) hn ?_ (dvd_mul_right _ _)
    (hzn.symm.pow_right.mul_left hzd.symm.pow) ?_
  · ring
  · have he : n * d ^ 3 - z ^ 3 = m := by linear_combination -e
    rw [he]
    exact h

#print axioms double_eq
#print axioms marks
#print axioms first_denominator
#print axioms second_denominator

end ThreeCubesResearch.ICN.Diagonal
