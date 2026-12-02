import Mathlib.Tactic

/-! Arithmetic consequences of the geometric height matrix for a rational
trisection of the fixed-source pencil. Degrees and pairings are doubled
or tripled to keep the statements integral. -/
namespace ThreeCubesResearch.ThreePoleTrisectionHeight

def degreeTwice (a b s t : ℤ) :=
  54*a^2 + 36*a*b + 18*b^2 - 36*a - 12*b -
  2*s*(b^2 - (if 3 ∣ b then 0 else 1)) -
  3*t*(b^2 - (if 2 ∣ b then 0 else 1))

theorem determinant_bound {s t : ℤ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ram : s+2*t ≤ 4) :
    72 ≤ 18*(18-2*s-3*t)-3*6^2 := by omega

theorem large_coefficient {a b s t : ℤ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ram : s+2*t ≤ 4) (hb : 2 ≤ b ∨ b ≤ -2) :
    10 ≤ degreeTwice a b s t := by
  have hbound : 0 ≤ 8 - 2*s - 3*t := by omega
  have hb4 : 4 ≤ b^2 := by
    rcases hb with h|h
    · nlinarith [mul_nonneg (show 0 ≤ b-2 by omega) (show 0 ≤ b+2 by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ -b-2 by omega) (show 0 ≤ -b+2 by omega)]
  have hsq := sq_nonneg (3*a+b-1)
  have he := mul_nonneg hbound (sq_nonneg b)
  unfold degreeTwice
  split_ifs <;> nlinarith

theorem only_small {a b s t : ℤ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ram : s+2*t ≤ 4) (small : degreeTwice a b s t ≤ 6) :
    (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) := by
  have hv : -1 ≤ b ∧ b ≤ 1 := by
    by_contra! h
    have hh : 2 ≤ b ∨ b ≤ -2 := by omega
    have := large_coefficient (a:=a) hs ht ram hh
    omega
  obtain ⟨hbl, hbu⟩ := hv
  interval_cases b <;> norm_num [degreeTwice] at small ⊢
  · by_cases h : a ≤ 0
    · nlinarith [sq_nonneg a]
    · have hh : 0 ≤ (a-1)*(a-1) := mul_self_nonneg _
      nlinarith
  · by_contra! hn
    rcases lt_or_gt_of_ne hn with h|h
    · nlinarith [sq_nonneg a]
    · have hh : 0 ≤ (a-1)*(a-1) := mul_self_nonneg _
      nlinarith
  · nlinarith [sq_nonneg a]

theorem rank_three_determinant {C : ℚ} (hC : C ≤ 8/3) :
    36 ≤ 6*(6*(6-C)-3*3)-3*(3*(6-C)-3*3)+3*(3*3-6*3) := by linarith

def wordDegree (a b c C Cc : ℚ) : ℚ :=
  9*(a^2+a*b+b^2)+9*c*(a+b)+9*c^2-9*(a+b)-6*c-3/2*C*c^2+3/2*Cc

theorem rank_three_large (a b c C Cc : ℚ) (hc : 2 ≤ c ∨ c ≤ -2)
    (hC : C ≤ 8/3) (hCc : 0 ≤ Cc) :
    5 ≤ wordDegree a b c C Cc := by
  have hc2 : 4 ≤ c^2 := by
    rcases hc with h|h
    · nlinarith [mul_nonneg (show 0 ≤ c-2 by linarith) (show 0 ≤ c+2 by linarith)]
    · nlinarith [mul_nonneg (show 0 ≤ -c-2 by linarith) (show 0 ≤ -c+2 by linarith)]
  have hcomp := mul_nonneg (show 0 ≤ 8/3-C by linarith) (sq_nonneg c)
  have h₁ := sq_nonneg (3*a+c-1)
  have h₂ := sq_nonneg (3*b+c-1)
  have h₃ := sq_nonneg (3*a+3*b+2*c-2)
  unfold wordDegree
  nlinarith only [hc2,hCc,hcomp,h₁,h₂,h₃]

#print axioms rank_three_determinant
#print axioms rank_three_large
#print axioms determinant_bound
#print axioms only_small
end ThreeCubesResearch.ThreePoleTrisectionHeight
