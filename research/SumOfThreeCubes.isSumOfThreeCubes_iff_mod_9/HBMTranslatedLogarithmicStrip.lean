import HBMTranslatedRationalSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Uniform line count for the three logarithms defining a face of a
cubic field's fundamental unit cone. The polynomial degrees and the ratio
of the strip thickness to the derivative control the count. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedLogarithmicStrip
open Finset Polynomial HBMTranslatedRationalSlope
open scoped Polynomial Classical

def value (a : Fin 3→ℝ) (q : Fin 3→ℝ[X]) (x : ℝ) := ∑ i,a i*Real.log ((q i).eval x)
def gradient (a : Fin 3→ℝ) (q : Fin 3→ℝ[X]) (x : ℝ) := ∑ i,a i*((q i).derivative.eval x/(q i).eval x)
def denom (q : Fin 3→ℝ[X]) := q 0*q 1*q 2
def numer (a : Fin 3→ℝ) (q : Fin 3→ℝ[X]) :=
  C (a 0)*(q 0).derivative*q 1*q 2+C (a 1)*(q 1).derivative*q 0*q 2+C (a 2)*(q 2).derivative*q 0*q 1

theorem safe_iff (q : Fin 3→ℝ[X]) (x : ℝ) : (denom q).eval x≠0 ↔ ∀ i,(q i).eval x≠0 := by
  simp only [denom,eval_mul,mul_ne_zero_iff,Fin.forall_fin_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    Fin.forall_fin_zero,and_true,and_assoc]

theorem rational (a : Fin 3→ℝ) (q : Fin 3→ℝ[X]) (x : ℝ) (nz : ∀ i,(q i).eval x≠0) :
    gradient a q x=(numer a q).eval x/(denom q).eval x := by
  dsimp only [gradient,numer,denom]
  rw [Fin.sum_univ_three]
  simp only [eval_add,eval_mul,eval_C]
  field_simp [nz]

theorem smooth (a : Fin 3→ℝ) (q : Fin 3→ℝ[X]) (x : ℝ) (nz : (denom q).eval x≠0) :
    HasDerivAt (value a q) ((numer a q).eval x/(denom q).eval x) x := by
  have non := (safe_iff q x).1 nz
  rw [←rational a q x non]
  dsimp only [value,gradient]
  apply HasDerivAt.fun_sum
  intro i _
  exact (((q i).hasDerivAt x).log (non i)).const_mul (a i)

theorem degrees (a : Fin 3→ℝ) (q : Fin 3→ℝ[X]) (d : ℕ) (bd : ∀ i,(q i).natDegree≤d) (c : ℝ) :
    (denom q*barrier (numer a q) (denom q) c).natDegree≤9*d := by
  have three (i j k : Fin 3) : (q i*q j*q k).natDegree≤3*d :=
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (bd i) (bd j)) (bd k)).trans_eq (by omega)
  have cd (i) : (C (a i)*(q i).derivative).natDegree≤d :=
    (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_derivative_le (q i)).trans ((Nat.sub_le _ _).trans (bd i)))
  have num (i j k : Fin 3) : (C (a i)*(q i).derivative*q j*q k).natDegree≤3*d :=
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le (cd i) (bd j)) (bd k)).trans_eq (by omega)
  have dn : (denom q).natDegree≤3*d := three ..
  have pn : (numer a q).natDegree≤3*d := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (num ..) (num ..))) (num ..))
  have dsq := natDegree_pow_le_of_le 2 dn
  have psq := natDegree_pow_le_of_le 2 pn
  have bar : (barrier (numer a q) (denom q) c).natDegree≤2*(3*d) :=
    (natDegree_sub_le _ _).trans (max_le psq ((Polynomial.natDegree_C_mul_le _ _).trans dsq))
  exact (natDegree_mul_le_of_le dn bar).trans_eq (by omega)

theorem lattice (a : Fin 3→ℝ) (q : Fin 3→ℝ[X]) (d : ℕ) (bd : ∀ i,(q i).natDegree≤d)
    (U : Finset ℤ) {c H : ℝ} (cp : 0<c) (m : ℕ) (mp : 0< m) (width : 2*H≤c/2*m) (z : ℝ)
    (thin : ∀ x∈U,|value a q x-z|≤H) (safe : ∀ x∈U,∀ i,(q i).eval (x:ℝ)≠0)
    (slope : ∀ x∈U,c≤|gradient a q x|) : U.card≤(9*d+1)*m := by
  apply (HBMTranslatedRationalSlope.lattice (value a q) (numer a q) (denom q) U cp m mp width z (smooth a q) thin
    (fun x hx => ⟨(safe_iff ..).2 (safe x hx),(rational a q x (safe x hx)) ▸ slope x hx⟩)).trans
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (degrees a q d bd c))

#print axioms lattice
end ThreeCubesResearch.HBMTranslatedLogarithmicStrip
