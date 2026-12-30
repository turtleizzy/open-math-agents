import Dec30QCFluxCoeff

/-! Weighted sums of absolute coefficients on rational polynomials. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


def mass (r : ℚ) (P : Poly) := ∑ i ∈ P.support, |P.coeff i| * r^i

theorem mass_nonneg (hr : 0 ≤ r) (P : Poly) : 0 ≤ mass r P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

theorem mass_superset (r : ℚ) {t : Finset ℕ} (ht : P.support ⊆ t) :
    mass r P = ∑ i ∈ t, |P.coeff i| * r^i := by
  apply Finset.sum_subset ht
  intro i _ hi
  rw [notMem_support_iff.mp hi,abs_zero,zero_mul]

theorem mass_range (r : ℚ) (hd : P.natDegree < d) :
    mass r P = ∑ i ∈ Finset.range d, |P.coeff i| * r^i :=
  mass_superset _ (fun i hi => Finset.mem_range.mpr ((le_natDegree_of_mem_supp i hi).trans_lt hd))

@[simp] theorem mass_zero (r : ℚ) : mass r 0=0 := by simp [mass]

@[simp] theorem mass_monomial (r a : ℚ) (i : ℕ) :
    mass r (C a*X^i) = |a| * r^i := by
  rw [mass_superset r (support_C_mul_X_pow_subset i a),Finset.sum_singleton,
    coeff_C_mul_X_pow,if_pos rfl]

@[simp] theorem mass_C (r a : ℚ) : mass r (C a) = |a| := by
  simpa using mass_monomial r a 0

@[simp] theorem mass_one (r : ℚ) : mass r 1=1 := by simpa using mass_C r 1

@[simp] theorem mass_X (r : ℚ) : mass r X=r := by simpa using mass_monomial r 1 1

theorem mass_nat (r : ℚ) (j : ℕ) : mass r (j:Poly)=j := by
  simpa using mass_C r j

theorem mass_C_mul (r a : ℚ) (P : Poly) : mass r (C a*P)=|a| * mass r P := by
  have hs : (C a*P).support ⊆ P.support := by
    intro i hi
    rw [mem_support_iff,coeff_C_mul] at hi
    exact mem_support_iff.mpr (right_ne_zero_of_mul hi)
  rw [mass_superset r hs]
  unfold mass
  rw [Finset.mul_sum]
  simp only [coeff_C_mul,abs_mul,mul_assoc]

theorem mass_neg (r : ℚ) (P : Poly) : mass r (-P)=mass r P := by
  simp [mass]

theorem mass_add (hr : 0 ≤ r) (P Q : Poly) :
    mass r (P+Q) ≤ mass r P+mass r Q := by
  rw [mass_superset r support_add,
    mass_superset r (Finset.subset_union_left (s₁:=P.support) (s₂:=Q.support)),
    mass_superset r (Finset.subset_union_right (s₁:=P.support) (s₂:=Q.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [coeff_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr _)

theorem mass_sub (hr : 0 ≤ r) (P Q : Poly) :
    mass r (P-Q) ≤ mass r P+mass r Q := by
  simpa only [sub_eq_add_neg,mass_neg] using mass_add hr P (-Q)

theorem mass_sum {ι : Type*} (hr : 0 ≤ r) (s : Finset ι) (f : ι → Poly) :
    mass r (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (mass_add hr _ _).trans (add_le_add le_rfl ih)

theorem decomp (P : Poly) :
    P=∑ i ∈ P.support, C (P.coeff i)*X^i := by
  simpa only [C_mul_X_pow_eq_monomial,Polynomial.sum] using P.sum_monomial_eq.symm

theorem mass_mul (hr : 0 ≤ r) (P Q : Poly) :
    mass r (P*Q) ≤ mass r P*mass r Q := by
  conv_lhs => rw [decomp P,decomp Q,Finset.sum_mul]
  apply le_trans (mass_sum hr _ _)
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  change mass r _ ≤ _
  apply le_trans (mass_sum hr _ _)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show C (P.coeff i)*X^i*(C (Q.coeff j)*X^j)=
      C (P.coeff i*Q.coeff j)*X^(i+j) by rw [map_mul,pow_add]; ring,
      mass_monomial,abs_mul,pow_add]
  exact le_of_eq (by ring)

theorem mass_pow (hr : 0 ≤ r) (P : Poly) (d : ℕ) :
    mass r (P^d) ≤ mass r P^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    exact (mass_mul hr _ _).trans (mul_le_mul_of_nonneg_right ih (mass_nonneg hr _))

theorem coeff_mass (hr : 0 ≤ r) (P : Poly) (i : ℕ) :
    |P.coeff i| * r^i ≤ mass r P := by
  by_cases hi : i∈P.support
  · exact Finset.single_le_sum
      (f:=fun i => |P.coeff i| * r^i)
      (fun k _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr k)) hi
  rw [notMem_support_iff.mp hi,abs_zero,zero_mul]
  exact mass_nonneg hr P

#print axioms mass_mul
#print axioms mass_pow
#print axioms coeff_mass

end
end Flux

end ThreeCubesResearch.QC
