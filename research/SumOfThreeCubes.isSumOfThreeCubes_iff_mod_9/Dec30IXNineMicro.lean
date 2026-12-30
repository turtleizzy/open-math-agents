import Mathlib

/-! Content comparisons at the first and last actual gaps of a cubic change. -/
namespace ThreeCubesResearch.IX.Nine

/-- Heights, contents and the X²Y order are divided by half the
last actual gap. The small fixed errors in the upper bound have
already been absorbed by changing the offset from 1/2 to 1/4. -/
theorem strict_order {a b e k j H t M N : ℝ}
    (hdeg : j+3*e = a+b-1) (hk : k ≤ e) (h0 : 0 ≤ k)
    (hi : a+j+1 ≤ 2*k) (ht : t ≤ 1)
    (hn : 1+t ≤ H)
    (hM : M + e*(2+t) + 2*j ≥ 2*(b-1))
    (hN : N + k*H ≤ b-1/4) : N < M := by
  have h1 := mul_le_mul_of_nonneg_left hn h0
  have h2 := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hk)
  linarith

/-- Right frame version at the first gap. -/
theorem strict_order_left {a b e k j H t M N : ℝ}
    (hdeg : j+3*e = a+b-1) (hk : k ≤ e) (h0 : 0 ≤ k)
    (hi : b+j ≤ 2*k) (ht : t ≤ 1)
    (hn : 1+t ≤ H)
    (hM : M + e*(2+t) + 2*j ≥ 2*a)
    (hN : N + k*H ≤ a+3/4) : N < M := by
  have h1 := mul_le_mul_of_nonneg_left hn h0
  have h2 := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hk)
  linarith

/-- u bounds the Y-indices on the left pair, v the X-indices on
the right pair. l is the degree left in the cross after division. -/
theorem degree_bound {a b k u v l d : ℕ}
    (hk : 1 ≤ k) (hu : 2*u+k ≤ a) (hv : 2*v+k+1 ≤ b)
    (hl : l+3*k = a+d-1) (hd : a-u ≤ v+l) :
    3*k+1 ≤ d+(a-k)/2+(b-1-k)/2 := by omega

theorem exclusion {b d : ℕ} (hb : b = 7 ∨ b = 8)
    (h : 3*4+1 ≤ d+(6-4)/2+(b-1-4)/2) : 11 ≤ d := by omega

#print axioms strict_order
#print axioms strict_order_left
#print axioms degree_bound
#print axioms exclusion

end ThreeCubesResearch.IX.Nine
