import Dec27RaySigns
import LocalSolutions

/-! Comparison of the quadratic test with the signed statement of the problem. -/
namespace ThreeCubesResearch.RayConic
open QuarticPencil SumOfThreeCubes
variable {n a b c : ℤ}

theorem pair (hn : n≠0) (h : a^3+b^3+c^3=n) (hb : b ≤ 0) (hc : c ≤ 0) :
    Near n ∨ Found (-n) := by
  have hf : Near n ∨ Far n := by
    rcases le_total c b with hle|hle
    · exact sorted hn h hb hle
    · exact sorted (a:=a) hn (by linarith only [h]) hc hle
  exact hf.imp_right (far hn)

theorem signed (hn : n≠0) (h : a^3+b^3+c^3=n) :
    Near n ∨ Found n ∨ Found (-n) := by
  have pos : ∀ x y z : ℤ, x^3+y^3+z^3=n → y ≤ 0 → z ≤ 0 →
      Near n ∨ Found n ∨ Found (-n) := by
    intro x y z e hy hz
    exact (pair hn e hy hz).imp_right Or.inr
  have neg : ∀ x y z : ℤ, x^3+y^3+z^3=n → 0 ≤ y → 0 ≤ z →
      Near n ∨ Found n ∨ Found (-n) := by
    intro x y z e hy hz
    rcases pair (a:=-x) (b:=-y) (c:=-z) (neg_ne_zero.mpr hn) (by linarith only [e])
      (by omega) (by omega) with hh|hh
    · exact Or.inl (by simpa using hh.neg)
    · exact Or.inr (Or.inl (by simpa using hh))
  rcases le_total b 0 with hb|hb
  · rcases le_total c 0 with hc|hc
    · exact pos a b c h hb hc
    rcases le_total a 0 with ha|ha
    · exact pos c a b (by linarith only [h]) ha hb
    · exact neg b a c (by linarith only [h]) ha hc
  · rcases le_total 0 c with hc|hc
    · exact neg a b c h hb hc
    rcases le_total 0 a with ha|ha
    · exact neg c a b (by linarith only [h]) ha hb
    · exact pos b a c (by linarith only [h]) ha hc

theorem all_levels (n : ℤ) : IsSumOfThreeCubes n ↔ Near n ∨ Found n ∨ Found (-n) := by
  constructor
  · rintro ⟨a,b,c,h⟩
    by_cases hn : n=0
    · rw [hn]
      exact Or.inl ⟨0,0,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
    exact signed hn h.symm
  · rintro (⟨a,b,c,h,_⟩|h|h)
    · exact ⟨a,b,c,h.symm⟩
    · exact h.sound
    · obtain ⟨x,y,z,hx⟩ := h.sound
      exact ⟨-x,-y,-z,by linarith only [hx]⟩

#print axioms all_levels

theorem original_iff :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → ¬ Near n → Found n ∨ Found (-n) := by
  constructor
  · intro H n hm hn
    exact ((all_levels n).mp ((H n).mpr hm)).resolve_left hn
  intro H n
  constructor
  · rintro ⟨a,b,c,h⟩
    apply (LocalSolutions.finite_iff n).mp
    intro m _
    refine ⟨a,b,c,?_⟩
    rw [h]
    simp
  intro h
  apply (all_levels n).mpr
  exact or_iff_not_imp_left.mpr (H n h)

#print axioms original_iff
end ThreeCubesResearch.RayConic
