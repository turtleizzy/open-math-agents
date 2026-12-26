import Dec26AnalyticFullList
import Mathlib.Tactic.Linarith

/-! A smaller discriminant list for three signed cubes.
For each v it suffices to consider |x| at most max (sqrt v) (cbrt |n|).
The inequalities below use only arithmetic in the integers. -/
namespace ThreeCubesResearch.Dec26ARPrunedList

open Dec26AnalyticFullList

def small (n x v : ℤ) : Prop :=
  x ^ 2 ≤ v ∨ (-|n| ≤ x ^ 3 ∧ x ^ 3 ≤ |n|)

def row (n x d v : ℤ) : Prop :=
  d ≠ 0 ∧ 0 ≤ v ∧ 3*d*v = 4*(n-x^3)-d^3 ∧ v ≡ d^2 [ZMOD 4] ∧ small n x v

/-- The middle coordinate always passes the extra size test. -/
theorem middle_small {n x y z : ℤ} (lo : y ≤ x) (hi : x ≤ z)
    (h : x^3 + y^3 + z^3 = n) : small n x ((y-z)^2) := by
  rcases le_total 0 y with hy | hy
  · have hx := pow_nonneg (le_trans hy lo) 3
    right
    constructor
    · exact le_trans (neg_nonpos.mpr (abs_nonneg n)) hx
    · have hxn : x^3 ≤ n := by
        linarith [pow_nonneg hy 3, pow_nonneg (le_trans (le_trans hy lo) hi) 3]
      exact le_trans hxn (le_abs_self n)
  rcases le_total z 0 with hz | hz
  · have hx : x^3 ≤ 0 := by nlinarith [pow_nonneg (neg_nonneg.mpr (le_trans hi hz)) 3]
    have hn : n ≤ x^3 := by
      nlinarith [pow_nonneg (neg_nonneg.mpr hy) 3, pow_nonneg (neg_nonneg.mpr hz) 3]
    exact Or.inr ⟨le_trans (neg_abs_le n) hn, le_trans hx (abs_nonneg n)⟩
  left
  have h1 : 0 ≤ z-y-x := by omega
  have h2 : 0 ≤ z-y+x := by omega
  nlinarith [mul_nonneg h1 h2]

def detected (n : ℤ) : Prop :=
  (∃ a : ℤ, a^3 = n) ∨ (∃ x d v u : ℤ, row n x d v ∧ v = u^2)

private theorem sorted {n x y z : ℤ} (lo : y ≤ x) (hi : x ≤ z)
    (h : x^3+y^3+z^3 = n) : detected n := by
  by_cases hd : y+z = 0
  · left
    refine ⟨x, ?_⟩
    rw [show z = -y by omega] at h
    linear_combination h
  right
  refine ⟨x,y+z,(y-z)^2,y-z,⟨hd,sq_nonneg _,?_,?_,middle_small lo hi h⟩,rfl⟩
  · rw [← h]
    ring
  · exact Int.modEq_iff_dvd.mpr ⟨y*z, by ring⟩

theorem detected_iff (n : ℤ) :
    detected n ↔ ∃ x y z : ℤ, x^3+y^3+z^3 = n := by
  constructor
  · rintro (⟨a,ha⟩ | ⟨x,d,v,u,⟨_,_,he,hp,_⟩,rfl⟩)
    · exact ⟨a,0,0,by simpa using ha⟩
    · obtain ⟨y,z,_,_,h⟩ := integer_pair_of_square x d u n hp he
      exact ⟨x,y,z,h⟩
  rintro ⟨x,y,z,h⟩
  rcases le_total x y with xy | yx
  · rcases le_total y z with yz | zy
    · exact sorted xy yz (by linear_combination h)
    rcases le_total x z with xz | zx
    · exact sorted xz zy (by linear_combination h)
    exact sorted zx xy (by linear_combination h)
  rcases le_total x z with xz | zx
  · exact sorted yx xz h
  rcases le_total y z with yz | zy
  · exact sorted yz zx (by linear_combination h)
  exact sorted zy yx (by linear_combination h)

#print axioms middle_small
#print axioms detected_iff
end ThreeCubesResearch.Dec26ARPrunedList
