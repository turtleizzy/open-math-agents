import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace ThreeCubesResearch.ChordFibers
open Polynomial

/-- The four expanded polynomials of the normalized Richmond curve. -/
noncomputable def rich (K : Type*) [Field K] : Fin 4 → K[X] :=
  ![monomial 0 1 + monomial 9 27,
    monomial 3 9 - monomial 0 1 - monomial 9 27,
    monomial 3 9 - monomial 6 27,
    monomial 1 3 - monomial 4 9 + monomial 7 27]

theorem independent (K : Type*) [Field K] [CharZero K] : LinearIndependent K (rich K) := by
  rw [Fintype.linearIndependent_iff]
  intro f h
  rw [Fin.sum_univ_four] at h
  have v (m : ℕ) := congrArg (fun q : K[X] => q.coeff m) h
  have a := v 0
  have b := v 1
  have c := v 3
  have d := v 6
  have r0 : rich K 0=monomial 0 1+monomial 9 27 := rfl
  have r1 : rich K 1=monomial 3 9-monomial 0 1-monomial 9 27 := rfl
  have r2 : rich K 2=monomial 3 9-monomial 6 27 := rfl
  have r3 : rich K 3=monomial 1 3-monomial 4 9+monomial 7 27 := rfl
  simp only [r0,r1,r2,r3,coeff_add,coeff_sub,coeff_smul,coeff_monomial,coeff_zero,
    smul_eq_mul] at a b c d
  norm_num at a b c d
  have h3 : (3:K)≠0 := by norm_num
  have h9 : (9:K)≠0 := by norm_num
  have h27 : (27:K)≠0 := by norm_num
  intro i
  fin_cases i <;> grind

theorem no_vertical {K : Type*} [Field K] {B : Fin 4 → K[X]} (hB : LinearIndependent K B)
    (P w : Fin 4 → K) (hP : ∃ j, P j≠0) (hw : ∀ j,w j≠0)
    (β : K[X]) (i : Fin 4) (hi : i≠3) :
    let α := ∑ j, (w j*P j^2) • B j
    β*C (P 3)-α*B 3≠0 ∨ β*C (P i)-α*B i≠0 := by
  intro α
  have hα : α≠0 := by
    intro e
    obtain ⟨j,h⟩ := hP
    exact (mul_ne_zero (hw j) (pow_ne_zero _ h)) ((Fintype.linearIndependent_iff.1 hB) _ e j)
  by_contra! h
  obtain ⟨d,g⟩ := h
  by_cases hd : P 3=0
  · rw [hd,Polynomial.C_0,mul_zero,zero_sub,neg_eq_zero] at d
    exact (mul_ne_zero hα (hB.ne_zero 3)) d
  · have e : α*((P 3) • B i-(P i) • B 3)=0 := by
      simp only [smul_eq_C_mul]
      linear_combination (C (P i))*d-(C (P 3))*g
    have he := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hα)
    exact hi (hB.eq_of_smul_apply_eq_smul_apply _ _ _ _ hd he)

theorem finite_common_of_projection {I K : Type*} [Field K] (F G : I → K[X])
    (hproj : {i | ∃ t : K, (F i).eval t=0 ∧ (G i).eval t=0}.Finite)
    (hvert : ∀ i, F i≠0 ∨ G i≠0) :
    {w : I×K | (F w.1).eval w.2=0 ∧ (G w.1).eval w.2=0}.Finite := by
  classical
  let A (i : I) := {t : K | (F i).eval t=0 ∧ (G i).eval t=0}
  have hA (i : I) : (A i).Finite := by
    rcases hvert i with f|g
    · apply (F i).roots.toFinset.finite_toSet.subset
      intro t ht
      exact Multiset.mem_toFinset.2 ((mem_roots f).2 ht.1)
    · apply (G i).roots.toFinset.finite_toSet.subset
      intro t ht
      exact Multiset.mem_toFinset.2 ((mem_roots g).2 ht.2)
  let X (i : I) := (fun t : K => (i,t)) '' A i
  apply (hproj.biUnion (t:=X) (fun i _ => (hA i).image _)).subset
  rintro ⟨i,t⟩ h
  exact Set.mem_iUnion.2 ⟨i,Set.mem_iUnion.2 ⟨⟨t,h⟩,t,h,rfl⟩⟩

#print axioms no_vertical
#print axioms finite_common_of_projection
#print axioms independent
end ThreeCubesResearch.ChordFibers
