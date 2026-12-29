import Dec29MapThreeDegrees

/-! A divisor of the norm of a cube minus a noncube on a quadratic cover. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K]

/-- Resultant of x^2-vx+w and x^3-b. -/
def res {R : Type*} [CommRing R] (b v w : R) : R := w^3-b*(v^3-3*v*w)+b^2

theorem root_of_res {b v w : K} (h : res b v w=0) :
    ∃ r : K, r^3 = b := by
  unfold res at h
  by_cases h0 : v^2-w=0
  · rw [← sub_eq_zero.mp h0] at h
    refine ⟨-v,sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n:=2) ?_)⟩
    linear_combination h
  refine ⟨(b+v*w)/(v^2-w),?_⟩
  rw [div_pow,div_eq_iff (pow_ne_zero _ h0)]
  linear_combination (b+v^3)*h

theorem norm_degree {b : K} (hb : ∀ a : K, a^3 ≠ b) {f v w : K[X]}
    (h : f ∣ res (C b) v w) : 3 ∣ f.natDegree := by
  apply degree_sum
  intro g hg hgf
  let _ : Fact (Irreducible g) := ⟨hg⟩
  have hz : res (algebraMap K (AdjoinRoot g) b) (AdjoinRoot.mk g v)
      (AdjoinRoot.mk g w)=0 := by
    have he := AdjoinRoot.mk_eq_zero.mpr (hgf.trans h)
    simpa only [res, map_pow, map_sub, map_add, map_mul, map_ofNat,
      AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq] using he
  obtain ⟨r,hr⟩ := root_of_res hz
  exact root_degree hb hr

theorem conic_degree {b : K} (hb : ∀ a : K, a^3 ≠ b)
    {A B p q Q W Z : K[X]} {d : ℕ}
    (h0 : p^3+3*p*q^2*Q-C b = A*W+Q*B*Z)
    (h1 : 3*p^2*q+q^3*Q=A*Z+B*W)
    (hd : (A^2-Q*B^2).natDegree = 2*d) : 3 ∣ d := by
  have h : A^2-Q*B^2 ∣ res (C b) (2*p) (p^2-Q*q^2) := by
    refine ⟨W^2-Q*Z^2, ?_⟩
    unfold res
    linear_combination (p^3+3*p*q^2*Q-C b + A*W+Q*B*Z) * h0 -
      Q*(3*p^2*q+q^3*Q + A*Z+B*W) * h1
  have hm := norm_degree hb h
  rw [hd] at hm
  omega

#print axioms root_of_res
#print axioms norm_degree
#print axioms conic_degree

end ThreeCubesResearch.MapThree
