import UniformFiniteProjection
import ChordFibers

namespace ThreeCubesResearch.UniformProjection
open Polynomial UniformFiberBezout ChordFibers

private def ri (o : Bool) : Fin 4 → Fin 4 :=
  if o then ![2,0,1,3] else ![0,2,1,3]

private theorem rinj (o : Bool) : Function.Injective (ri o) := by
  cases o <;> decide

private theorem rindep (K : Type*) [Field K] [CharZero K] (o : Bool) :
    LinearIndependent K (rho o (rvec (X:K[X]))) := by
  have hr : rvec (X:K[X])=rich K := by
    funext i
    fin_cases i <;> simp [rvec,rich,←C_mul_X_pow_eq_monomial,map_ofNat] <;> norm_num <;> ring
  rw [hr]
  have hr' : rho o (rich K)=rich K ∘ ri o := by
    cases o <;> funext i <;> fin_cases i <;> rfl
  rw [hr']
  exact (independent K).comp _ (rinj o)

private theorem nonvertical {K : Type*} [Field K] [CharZero K]
    (p : Fin 4 → K) (hp : ∃ j, p j≠0) (o : Bool) (i : Fin 3) :
    positiveDegreeForm p o 3≠0 ∨ positiveDegreeForm p o i.castSucc≠0 := by
  let B := rho o (rvec (X:K[X]))
  let P := fun j => C (p j)
  let w : Fin 4 → K := ![1,1,1,-1]
  have hw (j : Fin 4) : w j≠0 := by fin_cases j <;> simp [w]
  have hn := no_vertical (B:=B) (rindep K o) p w hp hw (mix B P) i.castSucc (by fin_cases i <;> decide)
  have hsum : (∑ j, (w j*p j^2) • B j)=mix P B := by
    simp [Fin.sum_univ_four,w,P,mix,smul_eq_C_mul]
    ring
  change mix B P * P 3 -mix P B *B 3≠0 ∨ mix B P*P i.castSucc-mix P B *B i.castSucc≠0
  simpa only [hsum] using hn

/-- The full exceptional set of pairs is finite as soon as the first path
has no common zero of its four coordinates. -/
theorem finite_exceptional {K : Type*} [Field K] [CharZero K] (j : Fin 14)
    (hP : ∀ x : K, ∃ a,first j x a≠0) :
    {w : K×K | ∃ i : Fin 3, chord (first j w.1) (omitZero j) w.2 3=0 ∧
        chord (first j w.1) (omitZero j) w.2 i.castSucc=0}.Finite := by
  classical
  let F (i : Fin 4) (x : K) := positiveDegreeForm (first j x) (omitZero j) i
  have per (i : Fin 3) :
      {w : K×K | (F 3 w.1).eval w.2=0 ∧ (F i.castSucc w.1).eval w.2=0}.Finite := by
    apply finite_common_of_projection
    · simpa only [F,eval_form_general,and_comm] using finite_projection (K:=K) j i
    · intro x
      exact nonvertical (first j x) (hP x) _ _
  have hu := Set.finite_iUnion per
  convert hu using 1
  ext w
  simp [F,eval_form_general]

#print axioms finite_exceptional
end ThreeCubesResearch.UniformProjection
