import Dec30IXConeSparse

/-! The real coefficient comparison at two rational directions. -/
namespace ThreeCubesResearch.IX.Block

open Polynomial

/-- If the sum is small and the other summand vanishes to order n,
the active low coefficients of this summand must also be small.
Here the polynomial p is the reduction after the weighted substitution. -/
theorem low_coefficients {K : Type*} [Field K] [CharZero K] {p : K[X]}
    {a : K} {m n r : ℕ} {b C L : ℝ}
    (ha : a ≠ 0) (hp : p ≠ 0) (h : (X-Polynomial.C a)^m ∣ p)
    (hd : p.natDegree = m+r) (hn : 1 ≤ n)
    (hL : 0 ≤ L) (hc : r*L ≤ C)
    (hval : b ≤ m*L+C)
    (hs : ∀ i ∈ p.support, i < n → b+i*L ≤ m*L+C) :
    b ≤ C ∨ b ≤ ((m:ℝ)-n+1)*L+2*C := by
  by_cases hr : n ≤ r
  · right
    have hr' := mul_le_mul_of_nonneg_right
      (show (n:ℝ) ≤ r by exact_mod_cast hr) hL
    linarith
  by_cases ht : p.natDegree < n
  · left
    have ht' := hs _ (natDegree_mem_support_of_nonzero hp) ht
    have hh : m ≤ p.natDegree := by omega
    have hh' := mul_le_mul_of_nonneg_right
      (show (m:ℝ) ≤ p.natDegree by exact_mod_cast hh) hL
    linarith
  have hex : ∃ i ∈ p.support, n-1-r ≤ i ∧ i ≤ n-1 := by
    by_contra! hno
    have hgap := Cone.support_gap (i:=n-1-r) (j:=n-1) ha hp h (by omega) (by
      intro i hi hi'
      by_contra he
      exact (not_lt_of_ge hi') (hno i (mem_support_iff.mpr he) hi))
    omega
  obtain ⟨i,hi,hi₁,hi₂⟩ := hex
  have hm := hs i hi (by omega)
  have hn' : (n:ℝ) ≤ i+1+r := by
    exact_mod_cast (show n ≤ i+1+r by omega)
  have hx := mul_le_mul_of_nonneg_right hn' hL
  right
  linarith

/-- Apply the previous lemma at either direction. The two differences
of vanishing orders cancel. -/
theorem paired {m n L b C D r x y : ℝ}
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hy : 0 ≤ y) (hr : r ≤ b+x)
    (h₁ : b ≤ C+b+x-r ∨ b ≤ (m-n+1)*L+2*(C+b+x-r))
    (h₂ : b ≤ D+y ∨ b ≤ (n-m+1)*L+2*(D+y)) :
    r ≤ L+C+D+x+y := by
  rcases h₁ with h | h
  · linarith
  rcases h₂ with h' | h' <;> linarith

#print axioms low_coefficients
#print axioms paired

end ThreeCubesResearch.IX.Block
