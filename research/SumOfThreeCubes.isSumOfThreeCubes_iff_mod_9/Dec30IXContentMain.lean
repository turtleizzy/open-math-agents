import Dec30IXConeSparse

/-! A sparse coefficient bound with the full common content retained. -/
namespace ThreeCubesResearch.IX.Content

open Polynomial

/-- The highest possible active index either enters the sparse
polynomial test or directly forces a large weighted order. -/
theorem single {K : Type*} [Field K] [CharZero K]
    {P : K[X]} {t : K} {m a i o j g : ℕ} {k L : ℤ}
    {w x ξ r M A D : ℝ}
    (ht : t ≠ 0) (hp : P ≠ 0) (hf : (X-C t)^m ∣ P)
    (ha : a=m+i+o) (hd : P.natDegree+i=a+g)
    (hw : 0 < w) (hx : x ≤ i*w) (hD : D ≤ j*w)
    (hl : ((L:ℝ)-1/2)*w ≤ M-A-D)
    (hr : r < A) (hg : r+g*w ≤ ξ)
    (hc : ξ-r-x-D ≤ k*w)
    (hu : ((o:ℝ)+g)*w ≤ a*w-x+ξ-D-A)
    (hz : ∀ n : ℕ, a*w-x+ξ-M < n*w → n*w ≤ a*w-x+ξ-D-A → P.coeff n = 0) :
    L-i-o-j-1 ≤ k := by
  have he : (P.natDegree:ℝ)+i=a+g := by exact_mod_cast hd
  have ht' := congrArg (fun z : ℝ => z*w) he
  by_cases h : (P.natDegree:ℝ)*w ≤ a*w-x+ξ-M
  · have hh := mul_nonneg (Nat.cast_nonneg (α := ℝ) g) hw.le
    have hk : (L:ℝ)-i-o-j-1 ≤ k := by
      apply (mul_le_mul_iff_left₀ hw).mp
      have h1 := mul_nonneg (Nat.cast_nonneg (α := ℝ) o) hw.le
      have h2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hw.le
      linarith
    exact_mod_cast hk
  have hu' : ((o+g:ℕ):ℝ)*w ≤ a*w-x+ξ-D-A := by simpa using hu
  have he' : P.natDegree=m+(o+g) := by omega
  have hgap := Cone.weighted_gap ht hp hf he' hw (not_le.mp h) hu' hz
  rw [Nat.cast_add] at hgap
  have hL : L ≤ (o:ℤ)+g+1 := by
    by_contra! hn
    have he1 : (o:ℝ)+g+2 ≤ L := by
      exact_mod_cast (show (o:ℤ)+g+2 ≤ L by omega)
    have h1 := mul_le_mul_of_nonneg_right he1 hw.le
    linarith
  have h2 : (g:ℝ) ≤ (k:ℝ)+i+j := by
    apply (mul_le_mul_iff_left₀ hw).mp
    linarith
  have h3 : (g:ℤ) ≤ k+i+j := by exact_mod_cast h2
  omega

#print axioms single

end ThreeCubesResearch.IX.Content
