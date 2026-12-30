import Mathlib

/-! Effective slopes and a possible drop inside a weighted gap. -/
namespace ThreeCubesResearch.IX.Drop

/-- Moving the comparison slope later in the gap makes the width
larger and gives a second case if the top coefficient is unavailable. -/
theorem alternative {a c c₀ g i i₀ o n w y ξ M : ℝ}
    (hc : c₀ + i*w-(i-g)*y ≤ c) (hi : i₀ ≤ i+o) (hw : 0 < w)
    (hn : 0 ≤ n) :
    a*w+c₀-c+ξ-M < (a-i₀+n)*w ∨ M ≤ ξ+o*w+(i-g)*y := by
  have h1 := mul_le_mul_of_nonneg_right hi hw.le
  have h2 := mul_nonneg hn hw.le
  by_cases h : a*w+c₀-c+ξ-M < (a-i₀+n)*w
  · exact Or.inl h
  · exact Or.inr (by linarith)

/-- The retained loss in the second alternative only involves the
slope in excess of the inherited order. -/
theorem lower {l i o g w y k H e ξ M A r : ℝ}
    (hw : 0 < w) (hl : 0 ≤ A+r)
    (hlow : (l-1/2)*w+k*(H-w)-e*y ≤ M-A-r)
    (hhigh : M ≤ ξ+o*w+(i-g)*y) :
    (l-o-3/2)*w+k*(H-w)-e*y-(i-g)*y < ξ ∧
    (l-o-1/2)*w+k*(H-w)-e*y-(i-g)*y ≤ ξ := by
  constructor <;> linarith

/-- With a common cubic height the two effective slopes have sum
at most one. -/
theorem tilt {i j : ℕ} {e w v H y t : ℝ}
    (he : 4 ≤ e) (hw : 0 < w)
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hy' : y < w) (ht' : t < v) (hq : w+y ≤ H) (hr : v+t ≤ H)
    (hi : 2*i ≤ e-2) (hj : 2*j ≤ e-1)
    (hb : 2*i*(w-y)+2*j*(v-t)+e*(2*H-w-v)<3/2*(w+v)) :
    i+j ≤ 1 := by
  have hs : 0 ≤ 2*H-w-v := by linarith
  have hc := mul_le_mul_of_nonneg_right he hs
  have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hy'.le)
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr ht'.le)
  by_contra! h
  by_cases h4 : 2 ≤ i
  · have h5 : 2 ≤ (i:ℝ) := by exact_mod_cast h4
    have h6 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr hy'.le)
    have h7 := mul_le_mul_of_nonneg_right (show 6 ≤ e by linarith) hs
    linarith
  by_cases h4' : 2 ≤ j
  · have h5 : 2 ≤ (j:ℝ) := by exact_mod_cast h4'
    have h6 := mul_le_mul_of_nonneg_right h5 (sub_nonneg.mpr ht'.le)
    have h7 := mul_le_mul_of_nonneg_right (show 5 ≤ e by linarith) hs
    linarith
  have hi' : i=1 := by omega
  have hj' : j=1 := by omega
  rw [hi',hj',Nat.cast_one] at hb
  linarith

theorem short {i j : ℕ} {e w v H y t L B : ℝ}
    (he : 4 ≤ e) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hq : w+y ≤ H) (hr : v+t ≤ H)
    (h : i+j=1)
    (hb : B < (L+1/2-2*i)*w+(3/2-2*j)*v+i*y+2*j*t-e*(2*H-w-v)) :
    B < L*w := by
  have hc := mul_le_mul_of_nonneg_right he (show 0 ≤ 2*H-w-v by linarith)
  rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    norm_num [h1,h2] at hb <;> linarith

/-- A single inherited loss forces both excess slopes to vanish.
The upper bound on the difference of the gap sizes can be supplied
by the common-height deficit or by transport across a block. -/
theorem slopes {i j : ℕ} {w v y t e S Z : ℝ}
    (hw : y < w) (hv : t < v) (he : 5 ≤ e)
    (hs : 0 ≤ S) (hu : y ≤ S) (hu' : t ≤ S)
    (h1 : w-v ≤ Z+S) (h2 : v-w ≤ Z+S)
    (hb : 2*i*(w-y)+2*j*(v-t)+(e-2)*S+Z < w+v) :
    i = 0 ∧ j = 0 := by
  have hc := mul_le_mul_of_nonneg_right he hs
  have hi := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hw.le)
  have hj := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sub_nonneg.mpr hv.le)
  constructor
  · by_contra h
    have hi' : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    have hm := mul_le_mul_of_nonneg_right hi' (sub_nonneg.mpr hw.le)
    linarith
  · by_contra h
    have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
    have hm := mul_le_mul_of_nonneg_right hj' (sub_nonneg.mpr hv.le)
    linarith

#print axioms alternative
#print axioms lower
#print axioms tilt
#print axioms short
#print axioms slopes

end ThreeCubesResearch.IX.Drop
