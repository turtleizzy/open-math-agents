import HBMTranslatedLogarithmicFace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The logarithmic boundary in HBM 2002 after (6.8) for the totally real
signature. Three independent real embedding rows give a nonvanishing lattice
partial derivative of the required inverse-height size. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRealUnitFace
open Finset Matrix HBMTranslatedGridBoundary HBMTranslatedPolynomialBoundary
open scoped Matrix Classical
variable {n : ℕ}

def form (M : Matrix (Fin 3) (Fin n) ℝ) (i : Fin 3) : Form n := ∑ j,MvPolynomial.C (M i j)*MvPolynomial.X j

theorem eval_form (M : Matrix (Fin 3) (Fin n) ℝ) (x : Grid n) (i : Fin 3) :
    atGrid (form M i) x=(M *ᵥ (fun j => (x j:ℝ))) i := by simp [atGrid,form,mulVec,dotProduct]

theorem partial_form (M : Matrix (Fin 3) (Fin n) ℝ) (x : Grid n) (i : Fin 3) (j : Fin n) :
    atGrid (MvPolynomial.pderiv j (form M i)) x=M i j := by
  classical
  simp [atGrid,form,MvPolynomial.pderiv_X,Pi.single_apply]

/-- A nonzero product in one conjugate direction forces a partial derivative
of inverse-height scale in a lattice coordinate. -/
theorem pull_slope (M : Matrix (Fin 3) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ) (inv : M*Z=1)
    (k : Fin 3) (a : ℝ) (nz : a≠0) : ∃ c : ℝ,0<c ∧ ∀ (T : ℕ),0<T → ∀ (x : Grid n) (r : Fin 3→ℝ),
      (∀ j,(x j).natAbs≤T) → r k*(M *ᵥ (fun j => (x j:ℝ))) k=a → ∃ j,c*(T:ℝ)⁻¹≤|(r ᵥ* M) j| := by
  let E := ∑ j,|M k j|
  let D := ∑ j,|Z j k|
  have e0 : 0≤E := sum_nonneg (fun _ _ => abs_nonneg _)
  have d0 : 0≤D := sum_nonneg (fun _ _ => abs_nonneg _)
  let c := |a|/((E+1)*(D+1))
  have cp : 0<c := div_pos (abs_pos.2 nz) (by positivity)
  refine ⟨c,cp,?_⟩
  intro T tp x r ht product
  let L := M *ᵥ (fun j => (x j:ℝ))
  let g := r ᵥ* M
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  have rev : g ᵥ* Z=r := by dsimp only [g];rw [vecMul_vecMul,inv,vecMul_one]
  have rv : ∑ j,g j*Z j k=r k := congrFun rev k
  have height : |L k|≤E*T := by
    dsimp only [L,mulVec,dotProduct]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j,|M k j| * (T:ℝ) := sum_le_sum (fun j _ => by
        rw [abs_mul];apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le.2 (ht j) : ((x j).natAbs:ℝ)≤T))
      _ = _ := (sum_mul ..).symm
  by_contra! small
  have bound : |r k|≤(c*(T:ℝ)⁻¹)*D := by
    rw [←rv]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ j,(c*(T:ℝ)⁻¹)*|Z j k| := sum_le_sum (fun j _ => by
        rw [abs_mul];apply mul_le_mul_of_nonneg_right _ (abs_nonneg _);exact (small j).le)
      _ = _ := (mul_sum ..).symm
  have ak : |a|=|r k| * |L k| := by rw [←abs_mul,product]
  have inc : |a|≤c*(E*D) := by
    calc
      _ = |r k| * |L k| := ak
      _ ≤ ((c*(T:ℝ)⁻¹)*D)*(E*T) := mul_le_mul bound height (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have strict : E*D<(E+1)*(D+1) := by nlinarith
  have eq : c*((E+1)*(D+1))=|a| := div_mul_cancel₀ _ (by positivity)
  exact (not_lt_of_ge inc) ((mul_lt_mul_of_pos_left strict cp).trans_eq eq)

/-- The right inverse allows two unused coordinate blocks or any fixed
finite-index chart. The only zero restriction is that logarithms are taken
at nonzero places. The coefficients can be arbitrary real numbers. -/
theorem face (M : Matrix (Fin 3) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin 3) ℝ) (inv : M*Z=1)
    (a : Fin 3→ℝ) (k : Fin 3) (nz : a k≠0) (H : ℝ) :
    ∃ C : ℕ,∀ (T : ℕ),0<T → ∀ (U : Finset (Grid n)) (z : ℝ),
    let L (x : Grid n) := M *ᵥ (fun j => (x j:ℝ))
    (∀ x∈U,∀ j,(x j).natAbs≤T) → (∀ x∈U,∀ i,L x i≠0) →
    (∀ x∈U,|(∑ i,a i*Real.log (L x i))-z|≤H/(T:ℝ)) → U.card≤C*(2*T+1)^(n-1) := by
  obtain ⟨c,cp,sl⟩ := pull_slope M Z inv k (a k) nz
  obtain ⟨C,bnd⟩ := HBMTranslatedLogarithmicFace.regular a (form M) c H cp
  refine ⟨C,?_⟩
  intro T tp U z L ht non thin
  have tr : 0<(T:ℝ) := by exact_mod_cast tp
  apply bnd T U (T:ℝ)⁻¹ z (inv_pos.2 tr) ht
  · simpa only [eval_form] using non
  · simpa only [HBMTranslatedLogarithmicFace.value,eval_form,div_eq_mul_inv] using thin
  intro x hx
  let r : Fin 3→ℝ := fun i => a i/L x i
  let g := r ᵥ* M
  have ge (j) : HBMTranslatedLogarithmicFace.gradient a (form M) x j=g j := by
    dsimp only [HBMTranslatedLogarithmicFace.gradient,g,vecMul,dotProduct,r,L]
    simp only [eval_form,partial_form]
    exact sum_congr rfl (fun i _ => by ring)
  have bnd := sl T tp x r (ht x hx) (div_mul_cancel₀ _ (non x hx k))
  simpa only [ge,g] using bnd

#print axioms face
end ThreeCubesResearch.HBMTranslatedRealUnitFace
