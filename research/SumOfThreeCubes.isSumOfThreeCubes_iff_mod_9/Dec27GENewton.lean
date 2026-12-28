import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Polynomial Newton substitution, with free second-order perturbation.
-/

namespace ThreeCubesResearch.Dec27GE.Newton

open Polynomial

variable {R : Type*} [CommRing R]

theorem expand_second (P A : R[X]) :
    ∃ Q : R[X], P.comp (X+A) = P + derivative P*A + A^2*Q := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0, by rw [C_comp, derivative_C]; ring⟩
  | add P S hp hs =>
    obtain ⟨Q, h⟩ := hp
    obtain ⟨V, k⟩ := hs
    exact ⟨Q+V, by rw [add_comp, derivative_add, h, k]; ring⟩
  | monomial n a ih =>
    obtain ⟨Q, h⟩ := ih
    refine ⟨Q*(X+A) + derivative (C a * X^n), ?_⟩
    rw [pow_succ, ← mul_assoc, mul_comp, X_comp, derivative_mul (g := X), derivative_X, h]
    ring

theorem newton_dvd (P J : R[X]) (h : P ∣ 1 + derivative P*J) :
    P^2 ∣ P.comp (X + P*J) := by
  obtain ⟨Q, hq⟩ := expand_second P (P*J)
  obtain ⟨S, hs⟩ := h
  refine ⟨S + J^2*Q, ?_⟩
  linear_combination hq + P*hs

theorem newton_perturb (P J L : R[X]) (h : P ∣ 1 + derivative P*J) :
    P^2 ∣ P.comp (X + P*J + L*P^2) := by
  rw [show X + P*J + L*P^2 = X + P*(J+P*L) by ring]
  apply newton_dvd
  obtain ⟨S, hs⟩ := h
  refine ⟨S + derivative P*L, ?_⟩
  linear_combination hs

theorem coprime_lift (P : R[X]) (h : IsCoprime P (derivative P)) :
    ∃ J : R[X], ∀ L : R[X], P^2 ∣ P.comp (X + P*J + L*P^2) := by
  obtain ⟨S, T, h⟩ := h
  refine ⟨-T, fun L => newton_perturb P (-T) L ?_⟩
  refine ⟨S, ?_⟩
  linear_combination -h

theorem composed_row {P A B K n : R[X]} (h : 4*n = 4*B^3 + A^3 + 3*A*K^2*P)
    (G Q : R[X]) (hg : P.comp G = P^2*Q) :
    4*(n.comp G) = 4*(B.comp G)^3 + (A.comp G)^3 +
      3*(A.comp G)*(K.comp G*P)^2*Q := by
  have h' := congrArg (fun T : R[X] => T.comp G) h
  simp only [add_comp, mul_comp, pow_comp, hg, ofNat_comp] at h'
  linear_combination h'

#print axioms expand_second
#print axioms newton_dvd
#print axioms newton_perturb
#print axioms coprime_lift
#print axioms composed_row

end ThreeCubesResearch.Dec27GE.Newton
