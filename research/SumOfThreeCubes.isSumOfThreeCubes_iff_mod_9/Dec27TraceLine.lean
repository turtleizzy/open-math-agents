import Dec27TraceFourth
import Dec27TraceEliminant

/-! A line and a cube norm from a cubic factor on the 3-isogenous twist. -/
namespace ThreeCubesResearch.CoordTrace

theorem test_sign {K : Type*} [Field K] {c d : K} (he : c^2=d^2) (u v w : K) :
    resultantTest c u v w 1=resultantTest d u v w 1 := by
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ he with h|h
  · rw [h]
  · rw [h]; unfold resultantTest; ring

theorem exceptional {K : Type*} [Field K] {a b c d s t u : K}
    (h : cubic s t u ∣ intersect a b c d) (hu : u≠0) (ha : a≠0)
    (hz : bottom a b s=0) :
    resultantTest d (-t/u) (s/u) (-1/u) 1=0 := by
  obtain ⟨_,h1,h2,h3⟩ := clean h
  rw [hz] at h1 h2 h3
  have h4 : 2*b*c= -(u*a^2) := by linear_combination h2
  have hd : 2*b*c≠0 := by rw [h4]; exact neg_ne_zero.mpr (mul_ne_zero hu (pow_ne_zero 2 ha))
  have ht := normalized (a:=a) hd
  have hs : 2*a*b-1= -(a^2*s) := by unfold bottom at hz; linear_combination hz
  have hm : b^2+2*a*c=t*a^2 := by linear_combination h1
  have he : c^2=d^2 := by linear_combination h3
  rw [test_sign he,hm,hs,h4] at ht
  rw [show -t/u=t*a^2/ -(u*a^2) by field_simp,
      show s/u= -(a^2*s)/ -(u*a^2) by field_simp,
      show -1/u=a^2/ -(u*a^2) by field_simp]
  exact ht

theorem line {n : ℤ} (hn : 3∣n) (h9 : ¬9∣n)
    {a b c s t u : RatFunc ℚ}
    (h : cubic s t u ∣ intersect a b c (4*baseD n)) (hu : u≠0)
    (hp : resultantTest (4*baseD n) (-t/u) (s/u) (-1/u) 1≠0) :
    a=0 ∧ s=b^2 ∧ t= -2*b*c ∧ u=c^2-(4*baseD n)^2 := by
  have ha : a=0 := by
    by_contra han
    exact hp (exceptional h hu han (bottom_zero hn h9 h han))
  subst a
  obtain ⟨_,h1,h2,h3⟩ := clean h
  unfold bottom at h1 h2 h3
  refine ⟨rfl,?_,?_,?_⟩
  · linear_combination -h1
  · linear_combination h2
  · linear_combination -h3

theorem norm {n : ℤ} (hn : 3∣n) (h9 : ¬9∣n)
    {a b c s t u : RatFunc ℚ}
    (h : cubic s t u ∣ intersect a b c (4*baseD n)) (hu : u≠0)
    (hp : resultantTest (4*baseD n) (-t/u) (s/u) (-1/u) 1≠0) :
    a=0 ∧ (c+4*baseD n)^3+b*(c+4*baseD n)^2*s+
      b^2*(c+4*baseD n)*t+b^3*u=(c+4*baseD n)^3 := by
  obtain ⟨ha,rfl,rfl,rfl⟩ := line hn h9 h hu hp
  exact ⟨ha,by ring⟩

#print axioms norm
end ThreeCubesResearch.CoordTrace
