import Dec30QCSftLarge

/-! Unbounded noncube levels of the same binary cubic in every prescribed progression. -/
namespace ThreeCubesResearch.QC

namespace Sft

open CubicPath PrimeDenominatorForms CubicValueCRT

variable {n b k m t s : ℤ} {p : ℕ}

variable {M : ℕ}

theorem next (h : M ≠ 0) (a L : ℤ) :
    ∃ b : ℤ, L < b ∧ b ≡ a [ZMOD (M:ℤ)] := by
  refine ⟨a+M*(|L-a|+1),?_,Int.modEq_iff_dvd.mpr ⟨-(|L-a|+1),by ring⟩⟩
  have g := le_mul_of_one_le_left (show 0 ≤ |L-a|+1 by have := abs_nonneg (L-a); omega)
    (show (1:ℤ) ≤ M by omega)
  have u := le_abs_self (L-a)
  omega

def Rich (k n : ℤ) : Prop :=
  ∀ M : ℕ, M ≠ 0 → ∀ L : ℕ,
    ∃ t s : ℤ, (L:ℤ) < s ∧ 2*s+L < t ∧ (L:ℤ)^3 < G k t s ∧
      G k t s ≡ n [ZMOD (M:ℤ)] ∧ ¬∃ i : ℤ, i^3=G k t s

theorem Admits.rich (h : Admits k n) (hk : 8 ≤ |k|) : Rich k n := by
  intro M hM L
  obtain ⟨x,y,u⟩ := h M hM
  obtain ⟨s,l,h₁⟩ := next hM y L
  obtain ⟨t,v,h₂⟩ := next hM x (max (2*s+L) (loss k s+bias k s))
  rw [max_lt_iff] at v
  obtain ⟨a,b⟩ := larger hk (show 0 < s by omega) v.2 (m:=(L:ℤ)) (by omega)
  refine ⟨t,s,l,v.1,a,?_,b⟩
  rw [←val]
  exact (respects (C k) h₂ h₁).trans (Int.modEq_iff_dvd.mpr u)

open SumOfThreeCubes

theorem necessary (h : Admits k n) :
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  obtain ⟨x,y,u⟩ := h 9 (by decide)
  rw [val] at u
  have d : G k x y ≡ n [ZMOD 9] := Int.modEq_iff_dvd.mpr u
  have g : IsSumOfThreeCubes (G k x y) := ⟨_,_,_,formula ..⟩
  exact fun v => mod_9_of_isSumOfThreeCubes _ g (v.imp d.trans d.trans)

#print axioms Admits.rich
#print axioms necessary

end Sft

end ThreeCubesResearch.QC
