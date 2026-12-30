import Dec30IXConeSparse

/-! Improved sparse estimate when a linear combination has a pure leading term. -/
namespace ThreeCubesResearch.IX.JetPure

open Polynomial

/-- Apply the sparse test with a pure component after a possible loss Z
in weighted order. The generic interval endpoint I + ξ - d - A still
uses the full pair. -/
theorem pure {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {t : K} {m g : ℕ} {w ξ I d M A Z : ℝ}
    (ht : t ≠ 0) (hp : P ≠ 0) (hf : (X-C t)^m ∣ P)
    (hd : P.natDegree = m + g)
    (hw : 0 < w) (hg : g*w ≤ ξ)
    (hu : g*w ≤ I + ξ - d - A)
    (hz : ∀ n : ℕ, I+ξ+Z-M < n*w → n*w ≤ I+ξ-d-A → P.coeff n = 0) :
    M - ξ ≤ Z + max (I - m*w) (A+d+w) := by
  by_cases h : (P.natDegree : ℝ)*w ≤ I+ξ+Z-M
  · rw [hd, Nat.cast_add] at h
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hw.le
    linarith [le_max_left (I - m*w) (A+d+w)]
  have hgap := Cone.weighted_gap ht hp hf hd hw (not_le.mp h) hu hz
  linarith [le_max_right (I - m*w) (A+d+w)]

/-- The pair test at an arbitrary degree, before replacing a change
of slope by a width bound. -/
theorem pair {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {t : K} {m g o : ℕ} {w ξ I d M A : ℝ}
    (ht : t ≠ 0) (hp : P ≠ 0) (hf : (X-C t)^m ∣ P)
    (hd : P.natDegree = m + (o + g))
    (hw : 0 < w) (hg : g*w ≤ ξ)
    (hu : ((o+g : ℕ) : ℝ)*w ≤ I + ξ - d - A)
    (hz : ∀ n : ℕ, I+ξ-M < n*w → n*w ≤ I+ξ-d-A → P.coeff n = 0) :
    M - ξ ≤ max (I - ((m:ℝ)+o)*w) (A+d+((o:ℝ)+1)*w) := by
  by_cases h : (P.natDegree : ℝ)*w ≤ I+ξ-M
  · rw [hd, Nat.cast_add, Nat.cast_add] at h
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hw.le
    linarith [le_max_left (I - ((m:ℝ)+o)*w) (A+d+((o:ℝ)+1)*w)]
  have hgap := Cone.weighted_gap ht hp hf hd hw (not_le.mp h) hu hz
  rw [Nat.cast_add] at hgap
  linarith [le_max_right (I - ((m:ℝ)+o)*w) (A+d+((o:ℝ)+1)*w)]

#print axioms pure
#print axioms pair

end ThreeCubesResearch.IX.JetPure
