import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The degree comparison from intersections with the conjugate translate. -/
namespace ThreeCubesResearch.QC

namespace Approach

def squares {n : ℕ} (f : Fin n → ℤ) : ℤ := ∑ i, (f i)^2

theorem degree_cauchy {n : ℕ} (f : Fin n → ℤ) {z : ℤ} (hs : ∑ i, f i=z) :
    z^2 ≤ (n:ℤ)*squares f := by
  rw [← hs]
  simpa [squares] using sq_sum_le_card_mul_sum_sq (s:=Finset.univ) (f:=f)

theorem degree_positive (h k : ℤ) (hh : 0<h) :
    200*(72*h*k-27*k^2)<(59*h+39*k)^2 := by
  have hp : 0 < (3481*h-4899*k)^2+91800*k^2 := by
    by_cases hk : k=0
    · rw [hk]
      nlinarith [sq_pos_of_pos hh]
    nlinarith [sq_nonneg (3481*h-4899*k),sq_pos_of_ne_zero hk]
  linarith

theorem degree_gain {h k N : ℤ} (hh : 0<h) (hk : 0≤k)
    (B C P : Fin 3 → ℤ) (U : Fin 6 → ℤ) (A : Fin 27 → ℤ)
    (hb : ∑ i, B i=h) (hc : ∑ i, C i=h) (hp : ∑ i, P i=h+k)
    (hu : ∑ i, U i=k) (ha : ∑ i, A i=4*h+3*k-N)
    (hbez : squares B+squares C+squares P+k^2+squares U+squares A ≤ (h+k)^2) :
    21*(h+k)<20*N := by
  have hi : 2*(4*h+3*k-N)^2 ≤ 72*h*k-27*k^2 := by
    have h₁ := degree_cauchy B hb
    have h₂ := degree_cauchy C hc
    have h₃ := degree_cauchy P hp
    have h₄ := degree_cauchy U hu
    have h₅ := degree_cauchy A ha
    norm_num at h₁ h₂ h₃ h₄ h₅
    linear_combination 18*h₁+18*h₂+18*h₃+9*h₄+2*h₅+54*hbez
  by_contra he
  have he := le_of_not_gt he
  have hj : 59*h+39*k ≤ 20*(4*h+3*k-N) := by linarith
  have hf := mul_self_le_mul_self (by linarith : 0≤59*h+39*k) hj
  nlinarith [degree_positive h k hh]

#print axioms degree_cauchy
#print axioms degree_positive
#print axioms degree_gain

end Approach

end ThreeCubesResearch.QC
