import Mathlib

/-! Recognition of the pure target by two relative norm coefficients. -/

namespace ThreeCubesResearch.IDWeight

open Polynomial

private theorem factor_bound {a T : ℤ}
    (h : (3*a-T)*(3*a^2+a*T+T^2)=9) : a=1 := by
  have hs : 0 ≤ 3*a^2+a*T+T^2 := by
    nlinarith [sq_nonneg a,sq_nonneg (a+2*T)]
  have hu : 1 ≤ 3*a-T := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg (show 3*a-T ≤ 0 by omega) hs
    omega
  have hb : 3*a^2+a*T+T^2 ≤ 9 := by
    nlinarith [mul_le_mul_of_nonneg_right hu hs]
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! bad
    · nlinarith [sq_nonneg (a+2*T),show a ≤ -2 by omega]
    · nlinarith [sq_nonneg (a+2*T),show 2 ≤ a by omega]
  have ht : -4 ≤ T ∧ T ≤ 4 := by
    constructor <;> by_contra! bad
    · nlinarith [sq_nonneg (6*a+T),show T ≤ -5 by omega]
    · nlinarith [sq_nonneg (6*a+T),show 5 ≤ T by omega]
  obtain ⟨ha,ha'⟩ := ha
  obtain ⟨ht,ht'⟩ := ht
  interval_cases a <;> interval_cases T <;> norm_num at *

private theorem factor_rat {a : ℤ} {t : ℚ}
    (h : (a:ℚ)^3+2*a*t^2-3*t^3=1) : a=1 := by
  have ht : IsIntegral ℤ (3*t) := by
    let f : Cubic ℤ := ⟨1,-2*a,0,-9*(a^3-1)⟩
    refine ⟨f.toPoly,Cubic.monic_of_a_eq_one (by rfl),?_⟩
    simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    linear_combination -9*h
  obtain ⟨T,hT⟩ : ∃ T : ℤ, (T:ℚ)=3*t := IsIntegrallyClosed.isIntegral_iff.mp ht
  have he : (3*(a:ℚ)-T)*(3*(a:ℚ)^2+a*T+(T:ℚ)^2)=9 := by
    rw [hT]
    linear_combination 9*h
  exact factor_bound (T:=T) (by exact_mod_cast he)

theorem recognition {n b c : ℚ} {a : ℤ} (h0 : n≠0)
    (h1 : (a:ℚ)^3-n*b^3=1) (h2 : c^3+2*n*c*a*b-3*n^2*b^3=0) :
    a=1 ∧ b=0 ∧ c=0 := by
  have ha : a=1 := by
    by_cases hc : c=0
    · rw [hc] at h2
      have he : b=0 := by
        simp [h0] at h2
        exact h2
      rw [he] at h1
      have ha' : (a:ℚ)=1 := by
        apply (show Odd 3 by decide).pow_injective
        simpa using h1
      exact_mod_cast ha'
    apply factor_rat (t:=n*b^2/c)
    field_simp
    linear_combination c^3*h1 + n*b^3*h2
  subst a
  simp [h0] at h1
  simp [h1] at h2
  exact ⟨rfl,h1,h2⟩

#print axioms recognition

end ThreeCubesResearch.IDWeight
