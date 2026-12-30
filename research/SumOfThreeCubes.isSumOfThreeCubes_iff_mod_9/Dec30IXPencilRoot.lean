import Mathlib

/-! A short linear lift from an approximate double root of a quadratic or cubic. -/
namespace ThreeCubesResearch.IX.Pencil

def value (a b c d t : ℤ) := a*t^3 + b*t^2 + c*t + d

def deriv (a b c t : ℤ) := 3*a*t^2 + 2*b*t + c

theorem linear_remainder (a b c d t : ℤ) :
    (6*a*c - 2*b^2)*t + (9*a*d-b*c) =
      9*a*value a b c d t - (3*a*t+b)*deriv a b c t := by
  unfold value deriv
  ring

theorem coefficient_bound {a b c d H : ℤ}
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H) :
    |6*a*c - 2*b^2| ≤ 10*H^2 ∧ |9*a*d - b*c| ≤ 10*H^2 := by
  have h0 : 0 ≤ H := (abs_nonneg _).trans ha
  have ac : |a| * |c| ≤ H^2 := by rw [sq]; exact mul_le_mul ha hc (abs_nonneg _) h0
  have bb : |b| * |b| ≤ H^2 := by rw [sq]; exact mul_le_mul hb hb (abs_nonneg _) h0
  have ad : |a| * |d| ≤ H^2 := by rw [sq]; exact mul_le_mul ha hd (abs_nonneg _) h0
  have bc : |b| * |c| ≤ H^2 := by rw [sq]; exact mul_le_mul hb hc (abs_nonneg _) h0
  constructor
  · apply (abs_sub _ _).trans
    rw [sq b,abs_mul,abs_mul,abs_mul,abs_mul]
    norm_num
    have e : b*b ≤ H^2 := by simpa using bb
    linarith [sq_nonneg H]
  · apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_mul]
    norm_num
    linarith

/-- The square modulus may be composite. The coefficient pair is nonzero
even if the leading coefficient vanishes, provided the degree is at least two. -/
theorem double_root {N H a b c d t : ℤ} (hH : 1 ≤ H)
    (ha : |a| ≤ H) (hb : |b| ≤ H) (hc : |c| ≤ H) (hd : |d| ≤ H)
    (hn : a ≠ 0 ∨ b ≠ 0)
    (hf : N^2 ∣ value a b c d t) (hg : N^2 ∣ deriv a b c t) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ |x| ≤ 10*H^2 ∧ |y| ≤ 10*H^2 ∧ N ∣ x*t+y := by
  by_cases u : 6*a*c-2*b^2 ≠ 0 ∨ 9*a*d-b*c ≠ 0
  · obtain ⟨h1,h2⟩ := coefficient_bound ha hb hc hd
    refine ⟨_,_,u,h1,h2,?_⟩
    rw [linear_remainder]
    exact dvd_trans (dvd_pow_self N (by decide : 2 ≠ 0))
      (dvd_sub (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _))
  push Not at u
  have u1 : b^2 = 3*a*c := by linarith [u.1]
  refine ⟨3*a,b,?_,?_,?_,?_⟩
  · rcases hn with h|h
    · exact Or.inl (mul_ne_zero (by decide) h)
    · exact Or.inr h
  · rw [abs_mul]
    norm_num
    nlinarith
  · nlinarith
  · rw [← Int.pow_dvd_pow_iff two_ne_zero]
    rw [show (3*a*t+b)^2 = 3*a*deriv a b c t by
      unfold deriv
      linear_combination u1]
    exact dvd_mul_of_dvd_right hg _

#print axioms linear_remainder
#print axioms coefficient_bound
#print axioms double_root

end ThreeCubesResearch.IX.Pencil
