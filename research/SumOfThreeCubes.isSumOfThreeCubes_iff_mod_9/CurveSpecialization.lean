import FlexAvoidance
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Choosing a polynomial path on a two-parameter family. A finite set of
bad parameter pairs can be avoided while retaining prescribed fibers at
zero and one. A pair of elimination polynomials bounds the bad fibers. -/

namespace ThreeCubesResearch.CurveSpecialization

open Polynomial

/-- An integer parameter avoids all forbidden pairs away from the two
interpolation nodes. At those nodes the second parameter stays fixed. -/
theorem avoid_pairs {K : Type*} [Field K] [CharZero K] (B : Set (K × K)) (hB : B.Finite)
    (g : K → K) : ∃ k : ℤ, ∀ z : K, z≠0 → z≠1 →
      (z,g z+(k:K)*z*(z-1)) ∉ B := by
  classical
  let loc (w : K × K) := (w.2-g w.1)/(w.1*(w.1-1))
  have hf := hB.image loc
  have hcast : Function.Injective (fun i : ℤ => (i:K)) := Int.cast_injective
  obtain ⟨k,hk⟩ := (hf.preimage hcast.injOn).exists_notMem
  refine ⟨k,fun z h0 h1 h => hk ?_⟩
  change (k:K) ∈ loc '' B
  refine ⟨_,h,?_⟩
  change (g z+(k:K)*z*(z-1)-g z)/(z*(z-1))=k
  apply (div_eq_iff (mul_ne_zero h0 (sub_ne_zero.mpr h1))).2
  ring

/-- A univariate resultant bounds all possible first coordinates of common
zeros. The inputs are polynomials in Y whose coefficients depend on X. -/
theorem finite_projection {K : Type*} [Field K] (f g : K[X][X]) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hpos : m≠0 ∨ n≠0)
    (hn : f.resultant g m n ≠ 0) :
    {x : K | ∃ y : K, (f.map (evalRingHom x)).eval y=0 ∧
      (g.map (evalRingHom x)).eval y=0}.Finite := by
  classical
  obtain ⟨a,b,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg hpos
  apply (f.resultant g m n).roots.toFinset.finite_toSet.subset
  rintro x ⟨y,hx,hy⟩
  apply Multiset.mem_toFinset.2
  apply (mem_roots hn).2
  have h := congrArg (fun p : K[X][X] => (p.map (evalRingHom x)).eval y) he
  simpa [IsRoot,hx,hy] using h.symm

/-- It suffices to test the resultant after a coefficient homomorphism.
This permits checking one finite-field fiber of an integer family. -/
theorem nonzero_resultant {R S : Type*} [CommRing R] [Field S] (φ : R →+* S)
    (f g : R[X]) {m n : ℕ} (hm : (f.map φ).natDegree=m) (hn : (g.map φ).natDegree=n)
    (hc : IsCoprime (f.map φ) (g.map φ)) : f.resultant g m n ≠ 0 := by
  have h := resultant_ne_zero _ _ hc
  rw [hm,hn,resultant_map_map] at h
  exact fun e => h (by rw [e,map_zero])

/-- Two finite projections imply finiteness of the exceptional pairs. -/
theorem finite_pairs {K : Type*} (B : Set (K × K))
    (hx : {x : K | ∃ y : K, (x,y) ∈ B}.Finite)
    (hy : {y : K | ∃ x : K, (x,y) ∈ B}.Finite) : B.Finite :=
  (hx.prod hy).subset fun w hw => ⟨⟨w.2,hw⟩,⟨w.1,hw⟩⟩

end ThreeCubesResearch.CurveSpecialization
