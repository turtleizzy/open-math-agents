import UniformFiberProjection
import Mathlib.Algebra.Polynomial.Roots

namespace ThreeCubesResearch.UniformProjection
open Polynomial UniformFiberBezout

theorem eval_form_general {R : Type*} [CommRing R] (p : Fin 4 → R) (o : Bool) (i : Fin 4) (y : R) :
    (positiveDegreeForm p o i).eval y=chord p o y i := by
  cases o <;> fin_cases i <;> simp [positiveDegreeForm,chord,mix,rho,rvec]

theorem finite_projection {K : Type*} [Field K] [CharZero K] (j : Fin 14) (i : Fin 3) :
    {x : K | ∃ y : K, chord (first j x) (omitZero j) y i.castSucc=0 ∧
                        chord (first j x) (omitZero j) y 3=0}.Finite := by
  classical
  let p := first j (X:ℤ[X])
  let f := positiveDegreeForm p (omitZero j) i.castSucc
  let g := positiveDegreeForm p (omitZero j) 3
  let R := f.resultant g 18 18
  let ψ := Int.castRingHom K
  have nz : R.map ψ≠0 := by
    intro h
    exact nonzero_resultant j i ((Polynomial.map_eq_zero_iff (Int.cast_injective (α:=K))).1 h)
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f g
    (form_degree _ _ _) (form_degree _ _ _) (m:=18) (n:=18) (by decide)
  apply (R.map ψ).roots.toFinset.finite_toSet.subset
  rintro x ⟨y,hy,hz⟩
  apply Multiset.mem_toFinset.2
  apply (mem_roots nz).2
  let φ := eval₂RingHom ψ x
  have pmap : (fun v => φ (p v))=first j x := by
    have z : φ (X:ℤ[X])=x := by simp [φ]
    exact (first_map φ j (X:ℤ[X])).trans (by rw [z])
  have hx (i' : Fin 4) :
      ((positiveDegreeForm p (omitZero j) i').map φ).eval y=
        chord (first j x) (omitZero j) y i' := by
    rw [form_map,pmap,eval_form_general]
  have ff : (f.map φ).eval y=0 := (hx _).trans hy
  have gg : (g.map φ).eval y=0 := (hx _).trans hz
  have hc := congrArg (fun q : ℤ[X][X] => (q.map φ).eval y) he
  have ha : φ R=0 := by simpa [R,ff,gg] using hc.symm
  simpa [IsRoot,φ,eval_map] using ha
#print axioms finite_projection
end ThreeCubesResearch.UniformProjection
