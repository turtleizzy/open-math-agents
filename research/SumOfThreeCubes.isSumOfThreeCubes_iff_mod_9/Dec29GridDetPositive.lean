import Dec29GridDetDivisors

/-! The positive sign and its monic parameter. -/
namespace ThreeCubesResearch.GridDet

open Polynomial

theorem double_parameter {a : ℤ} {t : ℚ}
    (h : 2*(a:ℚ)^3-9*a*t^2+2*t^3=2) : ∃ k : ℤ, (k:ℚ)=2*t := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  let f : Cubic ℤ := ⟨1,-9*a,0,8*(a^3-1)⟩
  refine ⟨f.toPoly,Cubic.monic_of_a_eq_one rfl,?_⟩
  simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
    algebraMap_int_eq,Int.coe_castRingHom]
  push_cast
  linear_combination 4*h

theorem primary {a : ℤ} {t : ℚ} (ha : a≠0)
    (h : 2*(a:ℚ)^3-9*a*t^2+2*t^3=2) : a=1 := by
  obtain ⟨T,hT⟩ := double_parameter h
  let d := a-T
  have e : (d:ℚ)*(15*a^2-6*a*(d:ℚ)-(d:ℚ)^2)=8 := by
    dsimp [d]
    push_cast
    rw [hT]
    linear_combination 4*h
  exact pos (d:=d) ha (by exact_mod_cast e)

def tracePart (n a b c : ℚ) := 2*c^3-9*n*c*a*b+n*(a^3+n*b^3)

theorem plus {n b c : ℚ} {a : ℤ} (hn : n≠0) (ha : a≠0)
    (h : (a:ℚ)^3-n*b^3=1) (hr : tracePart n a b c=n) :
    a=1 ∧ b=0 ∧ c=0 := by
  unfold tracePart at hr
  have hp : a=1 := by
    by_cases hc : c=0
    · rw [hc] at hr
      have e : (a:ℚ)=1 := by
        apply (show Odd 3 by decide).pow_injective
        apply mul_left_cancel₀ hn
        linear_combination (hr+n*h)/2
      exact_mod_cast e
    apply primary (t:=n*b^2/c) ha
    field_simp
    linear_combination (2*c^3-n^2*b^3)*h+n*b^3*hr
  subst a
  simp [hn] at h
  subst b
  simp at hr
  exact ⟨rfl,rfl,hr⟩

#print axioms double_parameter
#print axioms primary
#print axioms plus

end ThreeCubesResearch.GridDet
