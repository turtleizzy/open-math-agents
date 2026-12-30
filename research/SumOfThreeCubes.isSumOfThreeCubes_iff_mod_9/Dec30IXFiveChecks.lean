import Mathlib

/-! Finite band, coefficient, and weight calculations for the five-block test. -/
namespace ThreeCubesResearch.IX.Five

/-- Given the separated endpoints of the three narrow bands, there are only three
possible six-exponent patterns. The exponents are counted after adding four. -/
theorem six_indices {a b c d e f p j : ℤ} (h1 : 0 < a) (h2 : a ≤ b) (h3 : b < c)
    (h4 : c ≤ d) (h5 : d < e) (h6 : e ≤ f) (h7 : f < p) (hj : 0 ≤ j) (hj' : j < p)
    {S : Finset ℤ} (hs : ∀ i ∈ S,
      (a - 4*p ≤ j + (i-4)*p ∧ j + (i-4)*p ≤ b - 2*p) ∨
      (c - p ≤ j + (i-4)*p ∧ j + (i-4)*p ≤ d) ∨
      (e + p ≤ j + (i-4)*p ∧ j + (i-4)*p ≤ f + 3*p))
    (hc : 6 ≤ S.card) :
    (a ≤ j ∧ j ≤ b ∧ S = {0,1,2,4,6,7}) ∨
    (c ≤ j ∧ j ≤ d ∧ S = {0,1,3,4,6,7}) ∨
    (e ≤ j ∧ j ≤ f ∧ S = {0,1,3,5,6,7}) := by
  have h (i : ℤ) (hi : i ∈ S) :
      (i = 0 ∧ a ≤ j) ∨ i = 1 ∨ (i = 2 ∧ j ≤ b) ∨ (i = 3 ∧ c ≤ j) ∨
      (i = 4 ∧ j ≤ d) ∨ (i = 5 ∧ e ≤ j) ∨ i = 6 ∨ (i = 7 ∧ j ≤ f) := by
    have hp : 0 < p := by omega
    have hh := hs i hi
    have hil : 0 ≤ i := by
      by_contra! hneg
      have hle := mul_le_mul_of_nonneg_right (show i-4 ≤ -5 by omega) hp.le
      omega
    have hir : i ≤ 7 := by
      by_contra! hpos
      have hle := mul_le_mul_of_nonneg_right (show 4 ≤ i-4 by omega) hp.le
      omega
    interval_cases i <;> norm_num at hh ⊢ <;> omega
  have eq (T : Finset ℤ) (hT : T.card = 6) (hst : S ⊆ T) : S = T :=
    Finset.eq_of_subset_of_card_le hst (hT ▸ hc)
  by_cases hjc : j < c
  · have heq : S = {0,1,2,4,6,7} := eq _ (by decide) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have := h i hi
      omega)
    have h0 := h 0 (by rw [heq]; decide)
    have h2' := h 2 (by rw [heq]; decide)
    exact .inl ⟨by omega,by omega,heq⟩
  by_cases hje : j < e
  · have heq : S = {0,1,3,4,6,7} := eq _ (by decide) (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have := h i hi
      omega)
    have h4' := h 4 (by rw [heq]; decide)
    exact .inr (.inl ⟨by omega,by omega,heq⟩)
  have heq : S = {0,1,3,5,6,7} := eq _ (by decide) (by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have := h i hi
    omega)
  have h7' := h 7 (by rw [heq]; decide)
  exact .inr (.inr ⟨by omega,by omega,heq⟩)

section algebra
variable {R : Type*} [CommRing R]

theorem row_one (t : R) :
    -15 + 56*t - 63*t^2 + 35*t^4 - 21*t^6 + 8*t^7 =
    (t-1)^5 * (8*t^2 + 19*t + 15) := by ring

theorem row_two (t : R) :
    -5 + 14*t - 35*t^3 + 35*t^4 - 14*t^6 + 5*t^7 =
    (t-1)^5 * (5*t^2 + 11*t + 5) := by ring

theorem row_three (t : R) :
    -8 + 21*t - 35*t^3 + 63*t^5 - 56*t^6 + 15*t^7 =
    (t-1)^5 * (15*t^2 + 19*t + 8) := by ring

def A (s x y z : R) : R :=
  x*(8*s^8-21*s^4)+z*(5*s^9-14*s^5)+y*(15*s^10-56*s^6+63*s^2)

def B (s x y z : R) : R :=
  x*(-63*s^8+56*s^4-15)+z*(14*s^5-5*s)+y*(21*s^6-8*s^2)

def F (s x y z : R) : R := z*(s^4-1)+x*s^3-y*s

theorem split_rows (s x y z : R) (t : R) (ht : t = s^4) :
    (s*x*(-21*t^6+8*t^7) + s^2*z*(-14*t^6+5*t^7) + s^3*y*(63*t^5-56*t^6+15*t^7) =
      s^21 * A s x y z) ∧
    (s*x*(-15+56*t-63*t^2) + s^2*z*(-5+14*t) + s^3*y*(-8+21*t) =
      s * B s x y z) ∧
    (s*x*(35*t^4) + s^2*z*(-35*t^3+35*t^4) + s^3*y*(-35*t^3) =
      35*s^14 * F s x y z) := by
  subst t
  simp only [A,B,F]
  exact ⟨by ring,by ring,by ring⟩

theorem reverse {K : Type*} [Field K] {s : K} (hs : s ≠ 0) (x y z : K) :
    s^10 * A s⁻¹ x y z = -B s y x z ∧
    s^8 * B s⁻¹ x y z = -A s y x z / s^2 ∧
    s^4 * F s⁻¹ x y z = -F s y x z := by
  simp only [A,B,F]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem binomial_rem (s x y : R) :
    (21*y*s^6-63*x*s^8) + 42*x*s^8 = -21*s^5*(x*s^3-y*s) := by ring

end algebra

/-- Compare every listed weight with the proposed leading weight. -/
def dominates (a : ℝ) (l : List ℝ) : Prop := ∀ b ∈ l, b < a

theorem negative_weights {w x y : ℝ} (hw : w < 0) (hx : x = -3*w) (hy : y < -w) :
    dominates (x+4*w) [x+8*w,9*w,5*w,y+10*w,y+6*w,y+2*w] ∧
    dominates x [x+8*w,x+4*w,5*w,w,y+6*w,y+2*w] ∧
    x+3*w = 0 ∧ dominates 0 [4*w,y+w] := by
  simp [dominates]
  repeat' constructor
  all_goals linarith

theorem positive_weights {w x y : ℝ} (hw : 0 < w) (hx : x = w)
    (hy : -w < y) (hy' : y ≤ w) :
    dominates (y+10*w) [x+8*w,x+4*w,9*w,5*w,y+6*w,y+2*w] ∧
    dominates (x+8*w) [x+4*w,x,5*w,w,y+6*w,y+2*w] ∧
    x+3*w = 4*w ∧ dominates (4*w) [0,y+w] := by
  simp [dominates]
  repeat' constructor
  all_goals linarith

theorem missing_middle {w x y : ℝ} (hw : 0 < w) (hy : y = x+2*w) :
    dominates (y+10*w) [x+8*w,x+4*w,y+6*w,y+2*w] ∧
    y+6*w = x+8*w ∧ dominates (x+8*w) [x+4*w,x,y+2*w] ∧
    x+3*w = y+w := by
  simp [dominates]
  repeat' constructor
  all_goals linarith

theorem negative_choice {l m h w : ℝ} (hl : 0 < l) (hm : m < 0) (hh : h < 1)
    (hw : w = -l / (3-h)) :
    w < 0 ∧ l-h*w = -3*w ∧ m-h*w < -w := by
  have hd : 0 < 3-h := by linarith
  have hw' : w < 0 := hw ▸ div_neg_of_neg_of_pos (by linarith) hd
  have h0 := (eq_div_iff hd.ne').mp hw
  exact ⟨hw', by linarith, by nlinarith⟩

theorem positive_choice {l m h w : ℝ} (hm : 0 < m) (hl : m ≤ l)
    (hh : -1 < h) (hh' : h < 1) (hw : w = l / (1+h)) :
    0 < w ∧ l-h*w = w ∧ -w < m-h*w ∧ m-h*w ≤ w := by
  have hd : 0 < 1+h := by linarith
  have hw' : 0 < w := hw ▸ div_pos (by linarith) hd
  have h0 := (eq_div_iff hd.ne').mp hw
  exact ⟨hw',by linarith,by nlinarith,by linarith⟩

#print axioms row_one
#print axioms row_two
#print axioms row_three
#print axioms binomial_rem
#print axioms positive_weights
#print axioms missing_middle
#print axioms negative_choice
#print axioms positive_choice
#print axioms six_indices
#print axioms split_rows
#print axioms reverse
#print axioms negative_weights

end ThreeCubesResearch.IX.Five
