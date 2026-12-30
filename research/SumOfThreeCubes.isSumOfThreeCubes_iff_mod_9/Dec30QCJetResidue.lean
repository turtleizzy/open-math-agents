import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination

/-! The weighted residue polynomial is squarefree in the variable of the leading face. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

variable {K : Type*} [Field K] [CharP K 3] {A B G H : K[X]} {c : K} {j : ℕ}

theorem residue (hc : c ≠ 0) (hj : ¬3 ∣ j)
    (he : A*B*G=X^j*H^3-C c) : IsCoprime A B := by
  have hc₁ : X*derivative (A*B*G)=C (j:K)*(A*B*G+C c) := by
    rw [he,derivative_sub,derivative_C,derivative_mul,derivative_pow,
      derivative_pow,CharP.cast_eq_zero K 3,map_zero,zero_mul,zero_mul,mul_zero,
      add_zero,sub_zero,sub_add_cancel,derivative_X]
    have h : j ≠ 0 := by intro h;exact hj (h ▸ dvd_zero _)
    rw [show X^j=(X:K[X])*X^(j-1) by rw [← pow_succ',Nat.sub_add_cancel (by omega : j ≥ 1)]]
    ring
  have hu : (j:K)*c ≠ 0 :=
    mul_ne_zero (fun h => hj ((CharP.cast_eq_zero_iff K 3 j).mp h)) hc
  let w := C (((j:K)*c)⁻¹)
  have hw : w*C (j:K)*C c=1 := by
    unfold w
    rw [mul_assoc,← map_mul,← map_mul,inv_mul_cancel₀ hu,map_one]
  rw [derivative_mul,derivative_mul] at hc₁
  refine ⟨w*(X*(derivative B*G+B*derivative G)-C (j:K)*B*G),w*X*derivative A*G,?_⟩
  linear_combination w*hc₁+hw

theorem coprime_frame (hc : c ≠ 0) (hj : ¬3 ∣ j)
    (he : A*B*G=X^j*H^3-C c) :
    IsCoprime A B ∧ IsCoprime A G ∧ IsCoprime B G := by
  refine ⟨residue hc hj he,?_,?_⟩
  · exact residue hc hj (G:=B) (H:=H) (by rw [← he];ring)
  exact residue hc hj (G:=A) (H:=H) (by rw [← he];ring)

#print axioms residue
#print axioms coprime_frame

end Jet

end ThreeCubesResearch.QC
