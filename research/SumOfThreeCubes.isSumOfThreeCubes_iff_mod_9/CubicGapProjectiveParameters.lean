import CubicGapProjectiveElimination

/-! A single integral polynomial bounds all projective incidences above an
affine parameter in every residue characteristic. -/
namespace ThreeCubesResearch.CubicGapProjectiveParameters
open Polynomial
universe u

theorem parameter_in_ideal {A : Type u} [CommRing A] (I : Ideal A) (level : A)
    (algebraic : ∀ (K : Type u) [Field K] [CharZero K] (e : A →+* K),
      (∀ x ∈ I, e x=0) → IsAlgebraic ℤ (e level)) :
    ∃ B : ℤ[X], B≠0 ∧ aeval (R:=ℤ) level B∈I := by
  classical
  let ev := (aeval (R:=ℤ) level).toRingHom
  by_contra! none
  let S := (nonZeroDivisors (Polynomial ℤ)).map ev
  have dis : Disjoint (I : Set A) (S : Set A) := by
    apply Set.disjoint_left.mpr
    rintro x mem ⟨B,hB,rfl⟩
    exact none B (mem_nonZeroDivisors_iff_ne_zero.mp hB) mem
  obtain ⟨P,hP,inc,away⟩ := I.exists_le_prime_disjoint S dis
  let : P.IsPrime := hP
  let R := A ⧸ P
  let : CharZero R := by
    apply (CharZero.charZero_iff_forall_prime_ne_zero (R:=R)).mpr
    intro p hp hh
    have mem : (p:A)∈P := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [R] using hh)
    exact Set.disjoint_left.mp away mem
      ⟨Polynomial.C (p:ℤ),mem_nonZeroDivisors_iff_ne_zero.mpr (by simp [hp.ne_zero]),by simp [ev]⟩
  let K := FractionRing R
  letI : Algebra ℤ K := Ring.toIntAlgebra K
  let f : A →+* K := (algebraMap R K).comp (Ideal.Quotient.mk P)
  have zero (x : A) (hx : x∈I) : f x=0 := by
    simp [f,Ideal.Quotient.eq_zero_iff_mem.mpr (inc hx)]
  obtain ⟨B,bn,root⟩ := algebraic K f zero
  have hom (q : Polynomial ℤ) : f (ev q)=Polynomial.aeval (R:=ℤ) (f level) q := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp only [map_add,hq,hr]
    | monomial m z => rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp [ev]
  have hr : f (ev B)=0 := (hom B).trans root
  have hinj := IsFractionRing.injective R K
  have hz : Ideal.Quotient.mk P (ev B)=0 := hinj (by simpa [f] using hr)
  exact Set.disjoint_left.mp away (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    ⟨B,mem_nonZeroDivisors_iff_ne_zero.mpr bn,rfl⟩

theorem patch {A : Type u} [CommRing A] (old new level coord param : A)
    (alg : ∀ (K : Type u) [Field K] [CharZero K] (f : A→+*K),
      f old=0 → f new=0 → f level=0 → f coord≠0 → IsAlgebraic ℤ (f param)) :
    ∃ B : ℤ[X], B≠0 ∧ ∀ (K : Type u) [Field K] (f : A→+*K),
      f old=0 → f new=0 → f level=0 → f coord≠0 → B.eval₂ (Int.castRingHom K) (f param)=0 := by
  let S : Set A[X] := {C old,C new,C level,X*C coord-1}
  let I := Ideal.span S
  obtain ⟨B,bn,mem⟩ := parameter_in_ideal I (C param) (by
    intro K _ _ φ kill
    let f := φ.comp C
    have vanish (p : A[X]) (h : p∈S) : φ p=0 := kill p (Ideal.subset_span h)
    have inv := vanish (X*C coord-1) (by simp [S])
    simp only [map_sub,map_mul,map_one,sub_eq_zero] at inv
    apply alg K f
    · exact vanish _ (by simp [S])
    · exact vanish _ (by simp [S])
    · exact vanish _ (by simp [S])
    · intro bad
      change φ (C coord)=0 at bad
      simp [bad] at inv)
  refine ⟨B,bn,?_⟩
  intro K _ f h₁ h₂ h₃ nn
  let e := eval₂RingHom f (f coord)⁻¹
  have inc : I≤RingHom.ker e := by
    apply Ideal.span_le.mpr
    intro p hp
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    change e p=0
    rcases hp with rfl|rfl|rfl|rfl <;> simp [e,h₁,h₂,h₃,nn]
  have result : e (aeval (R:=ℤ) (C param) B)=0 := inc mem
  have heval (q : ℤ[X]) : e (aeval (R:=ℤ) (C param) q)=q.eval₂ (Int.castRingHom K) (f param) := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp [hq,hr]
    | monomial m z =>
      rw [←Polynomial.C_mul_X_pow_eq_monomial]
      change e (aeval (R:=ℤ) (C param) (C z*X^m))=eval₂RingHom (Int.castRingHom K) (f param) (C z*X^m)
      simp only [map_mul,map_pow,aeval_C,aeval_X]
      simp [e]
  rwa [heval] at result

theorem uniform {A : Type u} [CommRing A] {ι κ : Type} [Fintype ι] [Fintype κ]
    (old level param : A) (new : ι→A) (coords : κ→A)
    (alg : ∀ (K : Type u) [Field K] [CharZero K] (f : A→+*K) (i : ι),
      f old=0 → f (new i)=0 → f level=0 → (∃ j, f (coords j)≠0) → IsAlgebraic ℤ (f param)) :
    ∃ B : ℤ[X], B≠0 ∧ ∀ (K : Type u) [Field K] (f : A→+*K) (i : ι),
      f old=0 → f (new i)=0 → f level=0 → (∃ j, f (coords j)≠0) →
      B.eval₂ (Int.castRingHom K) (f param)=0 := by
  classical
  have each (i : ι×κ) := patch old (new i.1) level (coords i.2) param (by
    intro K _ _ f h g e c
    exact alg K f i.1 h g e ⟨i.2,c⟩)
  choose B nz bound using each
  refine ⟨∏ i, B i,Finset.prod_ne_zero_iff.mpr (by simpa using nz),?_⟩
  intro K _ f i h g e z
  obtain ⟨j,n⟩ := z
  change eval₂RingHom (Int.castRingHom K) (f param) (∏ i, B i)=0
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ (i,j)) (bound (i,j) K f h g e n)

#print axioms uniform
end ThreeCubesResearch.CubicGapProjectiveParameters
