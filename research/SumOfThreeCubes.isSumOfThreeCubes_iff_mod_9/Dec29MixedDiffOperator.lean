import Dec29MixedDiffMargin

/-! Bounding mixed differences using the sum of absolute coefficients of a product of binomials. -/
namespace ThreeCubesResearch.MixedDiff

open Polynomial

noncomputable def pair (f : ℕ → ℤ) : ℤ[X] →ₗ[ℤ] ℤ :=
  lsum (fun i => LinearMap.mul ℤ ℤ (f i))

lemma pair_eval (f : ℕ → ℤ) (P : ℤ[X]) : pair f P =
    ∑ i ∈ P.support, f i*P.coeff i := by
  rw [pair,lsum_apply,sum_def]
  simp

lemma pair_mono (f : ℕ → ℤ) (n : ℕ) (a : ℤ) : pair f (monomial n a) = f n*a := by
  rw [pair,lsum_apply,sum_monomial_index] <;> simp

lemma pair_mul (f : ℕ → ℤ) (j : ℕ) (P : ℤ[X]) :
    pair f ((X^j-1)*P) = pair (fun i => f (i+j)-f i) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,hp,hq,map_add]
  | monomial n a =>
    rw [sub_mul,one_mul,map_sub,X_pow_mul_monomial,pair_mono,pair_mono,pair_mono,sub_mul]

noncomputable def filterPoly : List ℕ → ℤ[X]
  | [] => 1
  | j :: L => (X^j-1)*filterPoly L

theorem pair_filter (f : ℕ → ℤ) (L : List ℕ) :
    pair f (filterPoly L) = mixed L f 0 := by
  induction L generalizing f with
  | nil => simpa [filterPoly,mixed] using pair_mono f 0 1
  | cons j L ih => rw [filterPoly,pair_mul,ih,mixed]

lemma bound_degree (L : List ℕ) : (filterPoly L).natDegree ≤ L.sum := by
  induction L with
  | nil => simp [filterPoly]
  | cons j L ih =>
    rw [filterPoly,List.sum_cons]
    exact natDegree_mul_le.trans (Nat.add_le_add
      ((natDegree_sub_le _ _).trans (by simp)) ih)

noncomputable def mass (L : List ℕ) :=
  ∑ i ∈ (filterPoly L).support, |(filterPoly L).coeff i|

theorem control (L : List ℕ) : Mass L (mass L+1) := by
  intro g hg f hf
  rw [←pair_filter,pair_eval]
  apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ i ∈ (filterPoly L).support, |(filterPoly L).coeff i| * g := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (hf _ ((le_natDegree_of_mem_supp i hi).trans
        (bound_degree L))).le (abs_nonneg _)
    _ = mass L*g := by rw [mass,Finset.sum_mul]
    _ < (mass L+1)*g := by rw [add_mul,one_mul];omega

#print axioms pair_filter
#print axioms control

end ThreeCubesResearch.MixedDiff
