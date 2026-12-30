import Mathlib

/-! Finite order inequalities at an internal change in the equal-height case. -/
namespace ThreeCubesResearch.IX.Tie

/-- If the middle product is minimal, the actual midpoint orders force disjoint
supports. Units here are the internal half-gap. -/
theorem central_ranges {e l m a b W p q c d u v s t K A B Z : ℝ}
    (he : 30 ≤ e) (hl : 1 ≤ l) (hm : 1 ≤ m) (hab : e = l + m)
    (ha : a = e+l) (hb : b = e+m+1)
    (hw : 2 ≤ W) (hp : 2*p ≤ l) (hq : 2*q ≤ m)
    (hu : u < (m+1/2)*W-d) (hv : v < (l+1/2)*W-c)
    (hk : 2*l*W-c-b+q ≤ K) (hk' : 2*m*W-d-a-1+p ≤ K)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hA : A = s+u-1-q) (hB : B = t+v-p)
    (hZ : Z = K+s+t-p-q) (h1 : Z ≤ A) (h2 : Z ≤ B) :
    s < b-(l-1/2)*W ∧ t < a-(m-1/2)*W ∧ s+t < e+3 ∧
    p+s+t < a ∧ q+s+t < b ∧ W < 4 := by
  have hs' : s < b-(l-1/2)*W := by linarith
  have ht' : t < a-(m-1/2)*W := by linarith
  have hl' : 2*l-1 < b := by linarith [mul_nonneg (show 0 ≤ l-1/2 by linarith) (show 0 ≤ W-2 by linarith)]
  have hm' : 2*m-1 < a := by linarith [mul_nonneg (show 0 ≤ m-1/2 by linarith) (show 0 ≤ W-2 by linarith)]
  have hsum : s+t < e+3 := by
    linarith [mul_nonneg (show 0 ≤ l+m-1 by linarith) (show 0 ≤ W-2 by linarith)]
  refine ⟨hs',ht',hsum,by linarith,by linarith,?_⟩
  by_contra! h
  linarith [mul_nonneg (show 0 ≤ l+m-1 by linarith) (show 0 ≤ W-4 by linarith)]

/-- The five proper alternatives other than the side pair violate the
listed width bounds. -/
theorem order_cases {e l m a b W p q c K u v s t A B Z : ℝ}
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hab : e = l + m)
    (ha : a = e+l) (hb : b = e+m+1)
    (hw : 2 ≤ W) (hp : 2*p ≤ l) (hq : 2*q ≤ m)
    (hv : v < (l+1/2)*W-c) (hv0 : 0 ≤ v)
    (hk : 2*l*W-c-b+q ≤ K)
    (hA : A = s+u-1-q) (hB : B = t+v-p) (hZ : Z = K+s+t-p-q)
    (h1 : A < B → A < Z → e*W+1/2+A < p+s+u)
    (h2 : B < A → B < Z → e*W+1/2+B < q+t+v)
    (h3 : Z < A → Z < B → e*W+1/2+Z < s+t)
    (h4 : Z = A → Z < B → e*W+1/2+Z < a+s+u)
    (h5 : Z = B → Z < A → e*W+1/2+Z < b+t+v) :
    A = B ∧ B ≤ Z := by
  have C1 : 2*e ≤ e*W := by nlinarith
  have C2 : b + p ≤ e*W+1/2 := by linarith
  have C3 : a + q ≤ e*W-1/2 := by linarith
  have C4 : p+q ≤ K+e*W+1/2 := by
    linarith [mul_nonneg (show 0 ≤ l-1/2 by linarith) (show 0 ≤ W-2 by linarith)]
  rcases lt_trichotomy A B with h|h|h
  · rcases lt_trichotomy A Z with hz|hz|hz
    · linarith [h1 h hz]
    · linarith [h4 hz.symm (by linarith)]
    · linarith [h3 hz (by linarith)]
  · exact ⟨h,le_of_not_gt (fun hz => by linarith [h3 (by linarith) hz])⟩
  · rcases lt_trichotomy B Z with hz|hz|hz
    · linarith [h2 h hz]
    · linarith [h5 hz.symm (by linarith)]
    · linarith [h3 (by linarith) hz]

#print axioms central_ranges
#print axioms order_cases

end ThreeCubesResearch.IX.Tie
