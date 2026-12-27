import Dec27MxSplit
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Exact criterion at every signed integer, using only the split part of
one divisibility on a family of plane cubics. -/
namespace ThreeCubesResearch.GUCone.Approx
open SumOfThreeCubes

def Meets (n : ℤ) : Prop :=
  ∃ k w y : ℤ, w+y^2≠0 ∧ T n k w y=0 ∧
    ∀ p : ℕ, p.Prime → p%3=1 → ∀ i : ℕ, (p:ℤ)^i∣w+y^2 → (p:ℤ)^i∣k

variable {n x y z : ℤ}

theorem meets_of_triple (he : x^3+y^3+z^3=n) (hd : x^2-x*z+z^2≠0) :
    Meets n := by
  obtain ⟨h,hw,_⟩ := T_of_K he rfl rfl
  exact ⟨_,_,_,by simpa using hd,h,fun _ _ _ _ hp => hp.trans hw⟩

theorem exact_criterion (n : ℤ) : IsSumOfThreeCubes n ↔ Meets n := by
  constructor
  · rintro ⟨x,y,z,he⟩
    by_cases h : x^2-x*z+z^2=0
    · have hx : x=0 := by nlinarith [sq_nonneg (x-z),sq_nonneg z]
      have hz : z=0 := by rw [hx] at h;nlinarith
      have en : 1^3+y^3+(-1)^3=n := by rw [he,hx,hz];ring
      exact meets_of_triple en (by decide)
    exact meets_of_triple he.symm h
  rintro ⟨k,w,y,hd,h,hp⟩
  obtain ⟨e,u,v,hh⟩ := normalize_T h hd
  have hc := hh.cube.1
  rw [hh.remove hp,one_mul,one_pow,one_mul] at hc
  exact ⟨-u,y,v,hc.symm⟩

theorem all_iff :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    (∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Meets n) := by
  constructor
  · exact fun h n ha => (exact_criterion n).mp ((h n).mpr ha)
  intro h n
  refine ⟨?_,fun ha => (exact_criterion n).mpr (h n ha)⟩
  rintro ⟨x,y,z,he⟩
  obtain ⟨U,hU⟩ := (exact_iff n).mp ⟨x,y,z,he.symm⟩
  exact necessary hU (dvd_zero _)

#print axioms exact_criterion
#print axioms all_iff
end ThreeCubesResearch.GUCone.Approx
