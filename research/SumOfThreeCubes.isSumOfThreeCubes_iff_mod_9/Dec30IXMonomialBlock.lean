import Mathlib

/-! The first and last intervening laws cannot be the same. -/
namespace ThreeCubesResearch.IX.Monomial

/-- The multiplicity n of the rational zero in the last cross. -/
theorem multiplicity {e v n I ξ J M d B H t r : ℝ}
    (he : 7 ≤ e) (hv : 0 < v)
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hh : v+t ≤ H)
    (hB : B=(2*e-3/2)*v-d-e*H)
    (hm : r+2*(e-1)*v-d-e*t ≤ M)
    (hs : M < ξ+B+3*v)
    (hi : (2*e-2)*v ≤ I)
    (hj : J ≤ v)
    (hn : I+ξ ≤ n*v+B+J)
    (ht : 0 ≤ t) :
    2*e-5 < n := by
  apply lt_of_mul_lt_mul_right _ hv.le
  have he' : 0 ≤ e := by linarith
  linarith [mul_le_mul_of_nonneg_left hh he',mul_nonneg he' ht]

/-- When the intervening physical law is unchanged its rational
factor consumes height in the opposite frame. -/
theorem distinct {e w v D n H t y z : ℝ}
    (he : 10 ≤ e) (hv : 0 < v) (hd : 0 ≤ D)
    (hw : w ≤ H+D)
    (ht : v+t ≤ H) (hh : H ≤ 2*v) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hn : 2*e-5 < n)
    (hint : ∃ i : ℤ, n=i ∧ ∃ j : ℤ, e=j)
    (hu : n*D < e*(D-H+t-y) + 9*w/2-z+(v+D)/2) :
    False := by
  obtain ⟨i,rfl,j,rfl⟩ := hint
  have hf : (2:ℝ)*j-4 ≤ i := by
    have hg : 2*j-5 < i := by exact_mod_cast hn
    exact_mod_cast (by omega : 2*j-4 ≤ i)
  have hpos : 0 ≤ (j:ℝ) := by linarith
  have hq := mul_le_mul_of_nonneg_left
    (show D-H+t-y ≤ D-v by linarith) hpos
  linarith [mul_le_mul_of_nonneg_right hf hd,
    mul_le_mul_of_nonneg_right he hd, mul_le_mul_of_nonneg_right he hv.le]

#print axioms multiplicity
#print axioms distinct

end ThreeCubesResearch.IX.Monomial
