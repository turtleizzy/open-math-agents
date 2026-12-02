import RescaledSectionTargets
import Mathlib.Algebra.Polynomial.Homogenize

/-! Projective certificates for a rational formula with linear cube sum. -/
namespace ThreeCubesResearch.SectionProjectiveCharts
open Polynomial

/-- For a reduced common denominator, the three numerator polynomials have
no nonconstant common divisor. -/
theorem primitive_numerators {A : Fin 3 → ℚ[X]} {D g : ℚ[X]}
    (h : ∑ i, (A i)^3=X*D^3) (common : ∀ i, g∣A i) (red : IsCoprime g D) :
    IsUnit g := by
  have div : g^3∣X*D^3 := h ▸ Finset.dvd_sum (fun i _ => pow_dvd_pow_of_dvd (common i) 3)
  have p : IsCoprime (g^3) (D^3) := red.pow_left.pow_right
  have dx : g^3∣X := p.dvd_of_dvd_mul_right div
  have bound := natDegree_le_of_dvd dx (X_ne_zero (R:=ℚ))
  rw [natDegree_pow,natDegree_X] at bound
  have gn : g≠0 := by rintro rfl; simp at dx
  have deg : g.natDegree=0 := by omega
  rw [eq_C_of_natDegree_eq_zero deg] at gn ⊢
  exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun e => gn (by rw [e,map_zero])))

noncomputable def value (P : ℤ[X]) (d : ℕ) (a b : ℤ) : ℤ :=
  MvPolynomial.eval ![a,b] (P.homogenize d)

/-- A univariate Bézout certificate gives an integer certificate throughout
a projective chart, with one fixed power of the opposite coordinate. -/
theorem chart_certificate (U A : Fin 3 → ℤ[X]) (k d : ℕ) (c : ℤ)
    (hu : ∀ i, (U i).natDegree≤k) (ha : ∀ i, (A i).natDegree≤d)
    (eq : ∑ i, U i*A i=C c) (a b : ℤ) :
    ∑ i, value (U i) k a b*value (A i) d a b=c*b^(k+d) := by
  have e := congrArg (fun P : ℤ[X] => P.homogenize (k+d)) eq
  simp only [homogenize_finsetSum,homogenize_C] at e
  simp_rw [fun i => homogenize_mul (U i) (A i) (hu i) (ha i)] at e
  have t := congrArg (MvPolynomial.eval ![a,b]) e
  simpa [value] using t

/-- Combining the charts puts a fixed nonzero integer into the ideal of
the three evaluated homogeneous coordinates at every primitive pair. -/
theorem projective_certificate (A B U V : Fin 3 → ℤ[X]) (d j k : ℕ) {c e : ℤ}
    (da : ∀ i,(A i).natDegree≤d) (db : ∀ i,(B i).natDegree≤d)
    (du : ∀ i,(U i).natDegree≤j) (dv : ∀ i,(V i).natDegree≤k)
    (x : ∑ i,U i*A i=C c) (y : ∑ i,V i*B i=C e)
    (swap : ∀ i a b, value (B i) d b a=value (A i) d a b) (a b : ℤ)
    (cop : IsCoprime a b) :
    ∃ W : Fin 3 → ℤ, ∑ i,W i*value (A i) d a b=e*c := by
  have h₁ := chart_certificate V B k d e dv db y b a
  simp_rw [swap] at h₁
  exact RescaledSectionTargets.combine_charts cop _ _ _ h₁ (chart_certificate U A j d c du da x a b)

#print axioms primitive_numerators
#print axioms chart_certificate
#print axioms projective_certificate
end ThreeCubesResearch.SectionProjectiveCharts
