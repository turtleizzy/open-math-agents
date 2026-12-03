module

public import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace ThreeCubesResearch.MordellJacobiOrder

variable {F K : Type*} [Field F] [Fintype F] [Field K]

public noncomputable def theta (χ φ : MulChar F K) (b : F) : K :=
  χ (-b) * φ b * jacobiSum χ φ

/-- Rescale the quadratic-character sum by the parameter b. -/
public theorem twisted_sum (χ φ : MulChar F K) {b : F} (hb : b≠0) :
    (∑ z : F, χ z*φ (z+b))=theta χ φ b := by
  classical
  calc
    _ = ∑ t : F, χ ((-b)*t)*φ ((-b)*t+b) :=
      (Equiv.sum_comp (Equiv.mulLeft₀ (-b) (neg_ne_zero.mpr hb))
        (fun z : F => χ z * φ (z+b))).symm
    _ = (χ (-b)*φ b) * ∑ t : F, χ t*φ (1-t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [show -b*t+b=b*(1-t) by ring, map_mul, map_mul]
      ring
    _ = _ := rfl

/-- Jacobi sums give the finite field size as a norm, with all
character corrections from the sextic twist included. -/
public theorem theta_norm {χ φ : MulChar F K} {b : F} (hb : b≠0)
    (hchar : ringChar K≠ringChar F) (hc : χ≠1) (hp : φ≠1) (hprod : χ*φ≠1) :
    theta χ φ b * theta χ⁻¹ φ⁻¹ b = (Fintype.card F : K) := by
  have hn := jacobiSum_mul_jacobiSum_inv hchar hc hp hprod
  have hx := (MulChar.apply_ne_zero_iff (χ:=χ)).2 (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hb))
  have hy := (MulChar.apply_ne_zero_iff (χ:=φ)).2 (isUnit_iff_ne_zero.mpr hb)
  dsimp only [theta]
  rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', ←hn]
  field_simp

/-- For a cubic character and the self-inverse quadratic character
the left side counts the points on y²=x³+b, using the elementary
root counts 1+χ+χ⁻¹ and 1+φ. -/
public theorem order_norm {χ φ : MulChar F K} {b : F} (hb : b≠0)
    (hchar : ringChar K≠ringChar F) (hc : χ≠1) (hp : φ≠1) (hprod : χ*φ≠1)
    (hquad : φ⁻¹=φ) :
    1+(Fintype.card F : K)+(∑ z : F, (1+χ z+χ⁻¹ z)*φ (z+b)) =
      (1+theta χ φ b)*(1+theta χ⁻¹ φ⁻¹ b) := by
  classical
  have hs : (∑ z : F, φ (z+b))=0 :=
    (Equiv.sum_comp (Equiv.addRight b) (fun z : F => φ z)).trans
      (MulChar.sum_eq_zero_of_ne_one hp)
  have hn := theta_norm hb hchar hc hp hprod
  rw [hquad] at hn ⊢
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib, hs, twisted_sum _ _ hb]
  linear_combination -hn

/-- Change variables in a finite sum while retaining all fiber multiplicities. -/
public theorem power_sum (f : F → K) (k : ℕ) [DecidableEq F] :
    (∑ x : F, f (x^k)) =
      ∑ z : F, (∑ x : F, if x^k=z then (1:K) else 0)*f z := by
  classical
  symm
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp [ite_mul]

/-- The norm identity for the actual curve-point count, given
the usual cube- and square-root multiplicity formulas. -/
public theorem actual_order [DecidableEq F] {χ φ : MulChar F K} {b : F} (hb : b≠0)
    (hchar : ringChar K≠ringChar F) (hc : χ≠1) (hp : φ≠1) (hprod : χ*φ≠1)
    (hquad : φ⁻¹=φ)
    (cubes : ∀ z : F, (∑ x : F, if x^3=z then (1:K) else 0)=1+χ z+χ⁻¹ z)
    (squares : ∀ z : F, (∑ y : F, if y^2=z then (1:K) else 0)=1+φ z) :
    1+(∑ x:F, ∑ y:F, if y^2=x^3+b then (1:K) else 0) =
      (1+theta χ φ b)*(1+theta χ⁻¹ φ⁻¹ b) := by
  simp_rw [squares, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_one]
  rw [← add_assoc]
  have hs := power_sum (fun z : F => φ (z+b)) 3
  simp_rw [cubes] at hs
  rw [hs]
  exact order_norm hb hchar hc hp hprod hquad

end ThreeCubesResearch.MordellJacobiOrder
#print axioms ThreeCubesResearch.MordellJacobiOrder.twisted_sum
#print axioms ThreeCubesResearch.MordellJacobiOrder.theta_norm
#print axioms ThreeCubesResearch.MordellJacobiOrder.order_norm
#print axioms ThreeCubesResearch.MordellJacobiOrder.power_sum
#print axioms ThreeCubesResearch.MordellJacobiOrder.actual_order
