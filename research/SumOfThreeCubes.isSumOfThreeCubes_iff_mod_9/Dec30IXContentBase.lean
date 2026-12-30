import Mathlib

/-! The contribution of ordinary content and a residual cofactor at a cubic change. -/
namespace ThreeCubesResearch.IX.Content

/-- A primitive right pair cannot account for the smaller content
alone in the alternating identity. -/
theorem shared {r s M A D : ℝ}
    (h : (r=s ∧ r ≤ M) ∨ (s=M ∧ s ≤ r) ∨ (M=r ∧ M ≤ s))
    (hs : s < A) (hd : 0 ≤ D) (hM : A+D < M) :
    r=s := by rcases h with h | h | h <;> linarith

/-- The cofactor contributes twice the relevant active index on
reversal. Only a positive middle-coefficient order incurs the further
loss G. L denotes l minus these two deductions. -/
theorem reserve {e k g G w l r L y H c d₁ d₂ M A : ℝ}
    (he : e=k+g) (hk : 0 ≤ k) (hH : w+y ≤ H)
    (hy : g*y ≤ G*w) (hl : L=l-2*r-G)
    (hd : d₁+g*w ≤ d₂)
    (hm : 2*(l-r)*w+d₂-c-e*y ≤ M)
    (ha : A = (e+l+1/2)*w-c-k*H) :
    (L-1/2)*w ≤ M-A-d₁ := by
  have ht := mul_le_mul_of_nonneg_left hH hk
  rw [he] at hm ha
  rw [hl]
  linarith

/-- A coefficient of least ordinary valuation gives an upper bound
for the weighted order, despite the basis change. -/
theorem restored {a w x K D r ξ ν : ℝ}
    (hl : a*w-x+ξ-D ≤ ν) (hu : ν ≤ r+(a+K)*w) :
    ξ-r-x-D ≤ K*w := by linarith

/-- The right endpoint of the forbidden interval extends beyond
the number of possibly missing coefficients. -/
theorem endpoint {k i o w H c c₀ A ξ a D r : ℝ}
    (hk : 0 ≤ k) (hH : w ≤ H) (hc : (i+o)*w ≤ c₀)
    (hA : A ≤ (a+1/2)*w-c-k*H)
    (hD : D ≤ (k+i-1/2)*w) (hξ : r*w ≤ ξ) :
    (o+r)*w ≤ a*w-(c-c₀)+ξ-D-A := by
  have ht := mul_le_mul_of_nonneg_left hH hk
  linarith

/-- The two deductions from the cofactor use disjoint parts of its
degree. The additional charge from the lost powers occurs at most once. -/
theorem sum {e k g n l m i j o q r s G H S T : ℤ}
    (he : e=k+g) (hd : l+m=e+n)
    (hc : r+s ≤ n) (hh : G+H ≤ g)
    (hi : 2*i+o ≤ l+g) (hj : 2*j+q ≤ m+g)
    (hS : 3*k+l-2*r-G-o-i-j ≤ S)
    (hT : 3*k+m-2*s-H-q-i-j ≤ T) :
    6*k+e-n-g-o-q-2*i-2*j ≤ S+T ∧
    6*k-2*n-3*g ≤ S+T ∧
    3*k-2*r-G-g+i-j ≤ S ∧
    3*k-2*s-H-g+j-i ≤ T := by omega

theorem pure {e l m i j o q S T : ℤ}
    (hd : l+m=e)
    (hi : 2*i+o ≤ l) (hj : 2*j+q ≤ m)
    (hS : 3*e+l-o-i-j ≤ S)
    (hT : 3*e+m-q-i-j ≤ T) :
    3*e+|i-j| ≤ max S T ∧
    7*e-o-q-2*i-2*j ≤ 2*max S T := by
  rw [abs_eq_max_neg]
  omega

#print axioms shared
#print axioms reserve
#print axioms restored
#print axioms endpoint
#print axioms sum
#print axioms pure

end ThreeCubesResearch.IX.Content
