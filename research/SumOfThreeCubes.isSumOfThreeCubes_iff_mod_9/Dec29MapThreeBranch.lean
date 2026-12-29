import Dec29MapThreeSplit
import Dec29MapThreeAxis

/-! A dichotomy on the line above the singular point of the reduction. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]

variable {A B V J : Polynomial (K[X])}

theorem Residue.bad (h : Residue A B V) (ha : eval 0 A = 0) :
    eval 0 B = 1 ∧ X^2 ∣ A := by
  obtain ⟨j,hj,hx⟩ := h.lift
  have hb := axis_zero hj ha
  refine ⟨hb,?_⟩
  obtain ⟨R,rfl⟩ := dvd_X.mpr ha
  suffices hr : eval 0 R=0 by
    obtain ⟨r,hr⟩ := dvd_X.mpr hr
    exact ⟨r, by rw [hr,pow_two,mul_assoc]⟩
  by_contra hr
  have h1 : R*(V^2-X^2*R^2*(C X)^2+X^2*R*B)=X*j^3 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K[X]))
    linear_combination hx
  have h2 := congrArg (eval (0:K[X])) h1
  have hv : eval 0 V = 0 := by simpa [hr] using h2
  obtain ⟨S,rfl⟩ := dvd_X.mpr hv
  have h3 : X*R*(S^2-R^2*(C X)^2+R*B)=j^3 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K[X]))
    linear_combination h1
  have h4 := congrArg (eval (0:K[X])) h3
  have h5 : eval 0 j=0 := by
    apply eq_zero_of_pow_eq_zero (n:=3)
    simpa using h4.symm
  obtain ⟨L,rfl⟩ := dvd_X.mpr h5
  have h6 : R*(S^2-R^2*(C X)^2+R*B)=X^2*L^3 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K[X]))
    linear_combination h3
  have h7 := congrArg (eval (0:K[X])) h6
  exact hr (quadratic_zero (S:=eval 0 S) (by simpa [hr,hb] using h7))

theorem Residue.alternatives (h : Residue A B V) :
    (eval 0 (eval 0 A) = 1 ∧ eval 0 (eval 0 B) = 0 ∧
      (eval 0 V = eval 0 A * X ∨ eval 0 V = -(eval 0 A * X))) ∨
    (eval 0 B = 1 ∧ X^2 ∣ A) := by
  by_cases ha : eval 0 A = 0
  · exact .inr (h.bad ha)
  · exact .inl (h.good ha)

#print axioms Residue.bad
#print axioms Residue.alternatives

end ThreeCubesResearch.MapThree
