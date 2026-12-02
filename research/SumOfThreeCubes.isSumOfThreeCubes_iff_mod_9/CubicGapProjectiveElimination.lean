import CubicGapIntegralElimination

/-! Integer elimination for projective parameter triples with arbitrary
denominator in the affine patch. -/
namespace ThreeCubesResearch.CubicGapProjectiveElimination
open Polynomial CubicGapIntegralElimination
universe u

/-- A distinguished coordinate that stays nonzero may be inverted before
integer elimination, uniformly through every residue-field evaluation. -/
theorem patch {A : Type u} [CommRing A] (old new level coord : A)
    (empty : ∀ (K : Type u) [Field K] [CharZero K] (f : A→+*K),
      f old=0 → f new=0 → f level=0 → f coord≠0 → False) :
    ∃ z : ℤ, z≠0 ∧ ∀ (K : Type u) [Field K] (f : A→+*K),
      f old=0 → f new=0 → f level=0 → f coord≠0 → (z:K)=0 := by
  let S : Set A[X] := {C old,C new,C level,X*C coord-1}
  let I := Ideal.span S
  obtain ⟨z,zn,mem⟩ := integer_in_ideal I (by
    intro K _ _ φ kill
    let f := φ.comp C
    have vanish (p : A[X]) (h : p∈S) : φ p=0 := kill p (Ideal.subset_span h)
    have inv := vanish (X*C coord-1) (by simp [S])
    simp only [map_sub,map_mul,map_one,sub_eq_zero] at inv
    apply empty K f
    · exact vanish _ (by simp [S])
    · exact vanish _ (by simp [S])
    · exact vanish _ (by simp [S])
    · intro bad
      change φ (C coord)=0 at bad
      simp [bad] at inv)
  refine ⟨z,zn,?_⟩
  intro K _ f h₁ h₂ h₃ nn
  let e := eval₂RingHom f (f coord)⁻¹
  have inc : I≤RingHom.ker e := by
    apply Ideal.span_le.mpr
    intro p hp
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    change e p=0
    rcases hp with rfl|rfl|rfl|rfl <;> simp [e,h₁,h₂,h₃,nn]
  have z₀ : e (z:A[X])=0 := inc mem
  simpa using z₀

/-- A finite chart family and finite list of outputs have a common finite
set of reduction primes whenever their characteristic-zero projective
simultaneous zeros are empty. -/
theorem uniform {A : Type u} [CommRing A] {ι κ : Type} [Fintype ι] [Fintype κ]
    (old level : A) (new : ι→A) (coords : κ→A)
    (empty : ∀ (K : Type u) [Field K] [CharZero K] (f : A→+*K) (i : ι),
      f old=0 → f (new i)=0 → f level=0 → (∃ j, f (coords j)≠0) → False) :
    ∃ M : ℤ, M≠0 ∧ ∀ (K : Type u) [Field K] (f : A→+*K) (i : ι),
      f old=0 → f (new i)=0 → f level=0 → (∃ j, f (coords j)≠0) → (M:K)=0 := by
  classical
  have each (i : ι×κ) := patch old (new i.1) level (coords i.2) (by
    intro K _ _ f h g e c
    exact empty K f i.1 h g e ⟨i.2,c⟩)
  choose M nz bound using each
  refine ⟨∏ i, M i,Finset.prod_ne_zero_iff.mpr (by simpa using nz),?_⟩
  intro K _ f i h g e z
  obtain ⟨j,n⟩ := z
  push_cast
  exact Finset.prod_eq_zero (Finset.mem_univ (i,j)) (bound (i,j) K f h g e n)

#print axioms uniform
end ThreeCubesResearch.CubicGapProjectiveElimination
