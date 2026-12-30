import Dec29ICNLine
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Group.Units.Basic

/-! Pairwise cancellation away from three and a shared prime denominator. -/

namespace ThreeCubesResearch.ICN.Line

variable {R : Type*} [CommRing R]

theorem cyclic (a b c : R) :
    quad b (-(a+b)) = quad a b ∧
    left b (-(a+b)) c = left a b c ∧
    right b (-(a+b)) c = right a b c ∧
    b * (-(a+b)) * (b + (-(a+b))) = a * b * (a+b) := by
  unfold quad left right
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem pair_cancel {a b c N : R}
    (hs : a * b * (a + b) = N + c ^ 3) (hq : IsUnit (quad a b))
    (ha : quad a b * a = 3 * c ^ 3) (hb : quad a b * b = 3 * c ^ 3) :
    left a b c = 0 ∧ right a b c = 0 ∧
    third (quad a b) N c a = 0 ∧ third (quad a b) N c b = 0 := by
  have he := hq.mul_right_inj.mp (ha.trans hb.symm)
  subst b
  unfold left right third
  unfold quad at ha ⊢
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination -3 * ha
  · linear_combination -3 * ha
  · linear_combination 3 * c * ha - 9 * c * hs
  · linear_combination 3 * c * ha - 9 * c * hs

variable {K : Type*} [Field K]

theorem shared_pole {a b c j : K} (hc : c ≠ 0) (hq : quad a b ≠ 0) (h3 : (3 : K) ≠ 0)
    (hs : a * b * (a + b) = c ^ 3) (hj : j = a ∨ j = b ∨ j = -(a + b)) :
    denom (quad a b) 0 c j = 0 ∧
    (j * left a b c ≠ 0 ∨ j * right a b c ≠ 0) ∧
    third (quad a b) 0 c j ≠ 0 ∧
    coeff (quad a b) 0 c = (3 * c * quad a b) ^ 3 := by
  have hj0 : j ≠ 0 := by
    intro hz
    apply pow_ne_zero 3 hc
    rw [← hs]
    rcases hj with h | h | h
    · rw [← h,hz]
      ring
    · rw [← h,hz]
      ring
    · rw [neg_eq_zero.mp (h.symm.trans hz)]
      ring
  refine ⟨by simp [denom],?_,?_,by unfold coeff cut; ring⟩
  · by_contra! h
    have ep := (pair a b c).1
    rw [hs] at ep
    apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) hj0) (pow_ne_zero 3 hc)
    linear_combination h.1 + h.2 - j*ep
  · unfold third
    simpa using mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h3) hc) (mul_ne_zero hq hj0)

#print axioms cyclic
#print axioms pair_cancel
#print axioms shared_pole

end ThreeCubesResearch.ICN.Line
