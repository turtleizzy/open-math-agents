import Dec27IDWeightCases

/-! The positive sign choice for the real part of the relative determinant norm. -/
namespace ThreeCubesResearch.IDWeight
open Polynomial

private theorem monic {x : ℚ} (A B C : ℤ)
    (h : x^3+A*x^2+B*x+C=0) : ∃ t : ℤ, (t:ℚ)=x := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  let f : Cubic ℤ := ⟨1,A,B,C⟩
  refine ⟨f.toPoly,Cubic.monic_of_a_eq_one (by rfl),?_⟩
  simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
    algebraMap_int_eq,Int.coe_castRingHom]
  push_cast
  linear_combination h

theorem primary {a : ℤ} {t : ℚ}
    (h : (a:ℚ)^3-42*a*t^2+85*t^3=1) : a=1 := by
  obtain ⟨T,hT⟩ := monic (x:=85*t) (-42*a) 0 (7225*(a^3-1)) (by
    push_cast
    linear_combination 7225*h)
  let d := 17*a-T
  have eq : (d:ℚ)*(561*a^2+9*a*(d:ℚ)-(d:ℚ)^2)=7225 := by
    dsimp [d]
    push_cast
    rw [hT]
    linear_combination 7225*h
  exact first_case (d:=d) (by exact_mod_cast eq)

def realPart (n a b c : ℚ) :=
  2*c^3-84*n*c*a*b+85*n*(a^3+n*b^3)

theorem plus_test {n b c : ℚ} {a : ℤ} (hn : n≠0)
    (h : (a:ℚ)^3-n*b^3=1) (hr : realPart n a b c=85*n) :
    a=1 ∧ b=0 ∧ c=0 := by
  unfold realPart at hr
  have hp : a=1 := by
    by_cases hc : c=0
    · rw [hc] at hr
      have e : (a:ℚ)=1 := by
        apply (show Odd 3 by decide).pow_injective
        apply mul_left_cancel₀ hn
        linear_combination (hr+85*n*h)/170
      exact_mod_cast e
    apply primary (t:=n*b^2/c)
    field_simp
    linear_combination (c^3-85*n^2*b^3/2)*h+n*b^3*hr/2
  subst a
  simp [hn] at h
  subst b
  simp at hr
  exact ⟨rfl,rfl,hr⟩

#print axioms primary
#print axioms plus_test

end ThreeCubesResearch.IDWeight
