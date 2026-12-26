import Dec26GridSize

/-! The same weighted sizes control the complementary cubic factor. -/

namespace ThreeCubesResearch.NormGrid

theorem Box.adjugate {n s V : ℤ} {P : Vec ℤ}
    (h : Box P s V) (hs : 1 ≤ s) (hn : |n| ≤ s^3) :
    Box (adj n P) s (2*V^2) := by
  have hp : 0 < s := by omega
  have hv := (abs_nonneg _).trans h.first
  constructor
  · change |P.r^2-n*P.s*P.t| ≤ _
    calc
      _ ≤ |P.r^2| + |n*P.s*P.t| := abs_sub _ _
      _ ≤ |P.r|^2 + s^3*|P.s| * |P.t| := by simp only [abs_pow,abs_mul]; gcongr
      _ = |P.r|^2+(s*|P.s|)*(s^2*|P.t|) := by ring
      _ ≤ V^2+V*V := by gcongr <;> first | exact h.first | exact h.second | exact h.third
      _ = _ := by ring
  · change s*|n*P.t^2-P.r*P.s| ≤ _
    calc
      _ ≤ s*(|n*P.t^2| + |P.r*P.s|) := mul_le_mul_of_nonneg_left (abs_sub _ _) hp.le
      _ ≤ s*(s^3*|P.t|^2+|P.r| * |P.s|) := by simp only [abs_pow,abs_mul]; gcongr
      _ = (s^2*|P.t|)^2+|P.r| * (s*|P.s|) := by ring
      _ ≤ V^2+V*V := by gcongr <;> first | exact h.first | exact h.second | exact h.third
      _ = _ := by ring
  · change s^2*|P.s^2-P.r*P.t| ≤ _
    calc
      _ ≤ s^2*(|P.s^2| + |P.r*P.t|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)
      _ = (s*|P.s|)^2+|P.r| * (s^2*|P.t|) := by rw [abs_pow,abs_mul]; ring
      _ ≤ V^2+V*V := by gcongr <;> first | exact h.first | exact h.second | exact h.third
      _ = _ := by ring

theorem Box.shift {n s V : ℤ} {P : Vec ℤ}
    (h : Box P s V) (hs : 1 ≤ s) (hn : |n| ≤ s^3) (z : ℤ) :
    Box (mul n (thetaSub z) P) s ((s+|z|)*V) := by
  have hp : 0 < s := by omega
  have hv := (abs_nonneg _).trans h.first
  simp only [thetaSub,mul,one_mul,zero_mul,mul_zero,add_zero]
  constructor
  · calc
      _ ≤ |(-z)*P.r| + |n*P.t| := abs_add_le _ _
      _ ≤ |z| * |P.r| + s^3*|P.t| := by simp only [abs_neg,abs_mul]; gcongr
      _ = |z| * |P.r| + s*(s^2*|P.t|) := by ring
      _ ≤ |z| * V + s*V := by gcongr <;> first | exact h.first | exact h.third
      _ = _ := by ring
  · calc
      _ ≤ s*(|(-z)*P.s| + |P.r|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le
      _ = |z| * (s*|P.s|)+s*|P.r| := by rw [abs_mul,abs_neg]; ring
      _ ≤ |z| * V+s*V := by gcongr <;> first | exact h.first | exact h.second
      _ = _ := by ring
  · calc
      _ ≤ s^2*(|(-z)*P.t| + |P.s|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)
      _ = |z| * (s^2*|P.t|)+s*(s*|P.s|) := by rw [abs_mul,abs_neg]; ring
      _ ≤ |z| * V+s*V := by gcongr <;> first | exact h.second | exact h.third
      _ = _ := by ring

theorem Box.unscale {s m T V : ℤ} {A : Vec ℤ}
    (h : Box (sc m A) s V) (hm : 0 < m) (hl : V ≤ m*T) :
    Box A s T := by
  obtain ⟨h0,h1,h2⟩ := h
  simp only [sc,abs_mul,abs_of_pos hm] at h0 h1 h2
  constructor
  · exact le_of_mul_le_mul_left (h0.trans hl) hm
  · apply le_of_mul_le_mul_left _ hm
    rw [mul_left_comm]
    exact h1.trans hl
  · apply le_of_mul_le_mul_left _ hm
    rw [mul_left_comm]
    exact h2.trans hl

#print axioms Box.adjugate
#print axioms Box.shift
end ThreeCubesResearch.NormGrid
