import Mathlib

/-! Finite inequalities for the sparse-coefficient test and for the two central tilts. -/
namespace ThreeCubesResearch.IX.Cone

/-- Both ends of the forbidden interval lie in the range needed in
the weighted gap lemma. The top index is a−i+g and the degree minus
the nonzero multiplicity is o+g. -/
theorem interval {a i g o e w H c c₀ r ξ M A : ℝ}
    (ha : A = (a+1/2)*w - c - e*H)
    (hc : c₀ + i*w ≤ c) (ho : o*w ≤ c₀) (hg : g*w ≤ ξ) (h2 : 0 ≤ g*w)
    (he : 0 ≤ e) (hw : w ≤ H) (hr : r < (e-1/2)*w) (hM : ξ < M) :
    a*w+c₀-c+ξ-M < (a-i+g)*w ∧
    (o+g)*w ≤ a*w+c₀-c+ξ-r-A := by
  have h1 := mul_le_mul_of_nonneg_left hw he
  constructor <;> linarith

/-- The integer bound on the degree of the leading multiplier. -/
theorem degree {l o g : ℕ} {e w H y c r s M A : ℝ}
    (he : 0 ≤ e) (hw : 0 < w) (hq : w+y ≤ H) (hr : r ≤ s)
    (ha : A = (e+l+1/2)*w-c-e*H)
    (hm : 2*l*w+s-c-e*y ≤ M)
    (ht : M < A+r+(o+g+1)*w) : l ≤ o+g+1 := by
  have hh := mul_le_mul_of_nonneg_left hq he
  by_contra! hn
  have hi : (o:ℝ)+g+2 ≤ l := by exact_mod_cast (show o+g+2 ≤ l by omega)
  have hl := mul_le_mul_of_nonneg_right hi hw.le
  linarith

theorem budget {e w v H L R c d A B : ℝ}
    (hA : A = (L+1/2)*w-c-e*(H-w))
    (hB : B = (R+1/2)*v-d-e*(H-v))
    (hU : (L-1)*w < B) (hV : (R-1)*v < A) :
    c+d+e*((H-w)+(H-v)) < 3/2*(w+v) := by linarith

theorem tilt {i j : ℕ} {e w v H c d : ℝ}
    (he : 4 ≤ e) (hw : 0 < w) (hv : 0 < v)
    (hq : w ≤ H) (hr : v ≤ H)
    (hc : 2*i*w ≤ c) (hd : 2*j*v ≤ d)
    (hb : c+d+e*((H-w)+(H-v)) < 3/2*(w+v)) :
    i+j ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_right he
    (add_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hr))
  by_contra! hn
  rcases le_total w v with h | h
  · have h2 : 2 ≤ (i:ℝ)+j := by exact_mod_cast (show 2 ≤ i+j by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 hw.le
    have h4 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)
    linarith
  · have h2 : 2 ≤ (i:ℝ)+j := by exact_mod_cast (show 2 ≤ i+j by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 hv.le
    have h4 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) i)
    linarith

/-- Once a central tilt is present, the other multiplier has a
strict height bound measured in first-gap units. -/
theorem short {e w v H L R c d A B : ℝ}
    (he : 4 ≤ e) (hq : w ≤ H) (hr : v ≤ H)
    (hA : A = (L+1/2)*w-c-e*(H-w))
    (hB : B = (R+1/2)*v-d-e*(H-v))
    (hV : (R-1)*v < A) (ht : 2*w ≤ c+d ∨ 2*v ≤ c+d) :
    B < L*w := by
  have h1 := mul_le_mul_of_nonneg_right he
    (add_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hr))
  cases ht <;> linarith

#print axioms interval
#print axioms degree
#print axioms budget
#print axioms tilt
#print axioms short

end ThreeCubesResearch.IX.Cone
