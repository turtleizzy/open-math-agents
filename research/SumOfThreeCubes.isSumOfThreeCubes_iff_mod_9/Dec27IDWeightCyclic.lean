import Dec27IDWeightPure

/-! A square discriminant obstruction to cyclic determinant weights. -/

namespace ThreeCubesResearch.IDWeight

open Polynomial

private theorem no_exception (p : ℚ) (h : p^3-12*p^2-6*p-1=0) : False := by
  have ht : IsIntegral ℤ p := by
    let f : Cubic ℤ := ⟨1,-12,-6,-1⟩
    refine ⟨f.toPoly,Cubic.monic_of_a_eq_one (by rfl),?_⟩
    simp only [f,Cubic.toPoly,eval₂_add,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C,
      algebraMap_int_eq,Int.coe_castRingHom]
    push_cast
    linear_combination h
  obtain ⟨a,ha⟩ : ∃ a : ℤ, (a:ℚ)=p := IsIntegrallyClosed.isIntegral_iff.mp ht
  subst p
  have hz : a^3-12*a^2-6*a-1=0 := by exact_mod_cast h
  have h7 := congrArg (Int.cast (R:=ZMod 7)) hz
  push_cast at h7
  have test : ∀ a : ZMod 7, a^3-12*a^2-6*a-1≠0 := by decide
  exact test _ h7

theorem nonsplit {p q : ℚ} (h : 4*p^3=(1+6*p)^2+3*q^2) : False := by
  have hp : p≠0 := by
    intro e
    rw [e] at h
    nlinarith [sq_nonneg q]
  let U := p^3-3*p^2-6*p-1
  let V := q*(p^3+6*p+2)
  have e : 4*U^3=3*V^2+729*p^6 := by
    dsimp [U,V]
    linear_combination (p^3+6*p+2)^2*h
  have hu : U≠0 := by
    intro hz
    rw [hz] at e
    nlinarith [sq_nonneg V,pow_pos (sq_pos_of_ne_zero hp) 3]
  have hv : (27*p^3+V)*(27*p^3-V)≠0 := by
    intro hz
    have hu' : U=9*p^2 := by
      apply (show Odd 3 by decide).pow_injective
      linear_combination (e-3*hz)/4
    apply no_exception p
    dsimp [U] at hu'
    linear_combination hu'
  apply (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremThree)
    (27*p^3+V) (27*p^3-V) (6*p*U) (left_ne_zero_of_mul hv)
    (right_ne_zero_of_mul hv) (mul_ne_zero (mul_ne_zero (by norm_num) hp) hu)
  linear_combination -54*p^3*e

/-- The polynomial is X³−6X²+(12−3p)X−9. -/
theorem no_square_discriminant (p d : ℚ) :
    -27*((1+6*p)^2-4*p^3) ≠ d^2 := by
  intro h
  apply nonsplit (p:=p) (q:=d/9)
  linear_combination h/27

#print axioms nonsplit
#print axioms no_square_discriminant

end ThreeCubesResearch.IDWeight
