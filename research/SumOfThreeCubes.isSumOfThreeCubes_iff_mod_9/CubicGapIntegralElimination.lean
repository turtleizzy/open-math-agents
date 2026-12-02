import Mathlib

/-! Integer elimination of any geometrically empty affine locus. Prime-ideal
avoidance supplies a characteristic-zero field if the ideal misses every
nonzero rational integer. In particular no effectiveness assumption on a
Nullstellensatz certificate is needed. -/
namespace ThreeCubesResearch.CubicGapIntegralElimination

universe u

theorem integer_in_ideal {A : Type u} [CommRing A] (I : Ideal A)
    (empty : ∀ (K : Type u) [Field K] [CharZero K] (f : A →+* K),
      (∀ a ∈ I, f a=0) → False) : ∃ z : ℤ, z≠0 ∧ (z:A)∈I := by
  classical
  by_contra! none
  let S := (nonZeroDivisors ℤ).map (Int.castRingHom A)
  have dis : Disjoint (I : Set A) (S : Set A) := by
    apply Set.disjoint_left.mpr
    rintro x mem ⟨z,hz,rfl⟩
    exact none z (mem_nonZeroDivisors_iff_ne_zero.mp hz) mem
  obtain ⟨P,hP,inc,away⟩ := I.exists_le_prime_disjoint S dis
  let : P.IsPrime := hP
  let B := A ⧸ P
  let : CharZero B := by
    apply (CharZero.charZero_iff_forall_prime_ne_zero (R:=B)).mpr
    intro p hp hh
    have mem : ((p:ℤ):A)∈P := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa [B] using hh
    exact Set.disjoint_left.mp away mem
      ⟨(p:ℤ),mem_nonZeroDivisors_iff_ne_zero.mpr (by exact_mod_cast hp.ne_zero),rfl⟩
  let K := FractionRing B
  let f : A →+* K := (algebraMap B K).comp (Ideal.Quotient.mk P)
  apply empty K f
  intro a ha
  have hz : Ideal.Quotient.mk P a=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (inc ha)
  simp [f,hz]

/-- Given three equations with no common characteristic-zero point, evaluating
the third equation to zero gives a single bound on every common divisor of
the first two, uniformly over *all* integer evaluations. -/
theorem conic_bound {A : Type u} [CommRing A] (old new level : A)
    (empty : ∀ (K : Type u) [Field K] [CharZero K] (f : A →+* K),
      f old=0 → f new=0 → f level=0 → False) :
    ∃ R : ℤ, 0<R ∧ ∀ (e : A →+* ℤ) (p : ℤ), e level=0 → p∣e old → p∣e new → p∣R := by
  let I : Ideal A := Ideal.span {old,new,level}
  obtain ⟨z,zn,mem⟩ := integer_in_ideal I (by
    intro K _ _ f ker
    apply empty K f <;> apply ker <;> apply Ideal.subset_span <;> simp)
  refine ⟨|z|,abs_pos.mpr zn,?_⟩
  intro e p lev po pn
  let J : Ideal ℤ := Ideal.span {p}
  have le : I ≤ J.comap e := by
    apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    change e a∈Ideal.span {p}
    rw [Ideal.mem_span_singleton]
    rcases ha with rfl|rfl|rfl
    · exact po
    · exact pn
    · rw [lev]; exact dvd_zero _
  have hz := le mem
  change e (z:A)∈Ideal.span {p} at hz
  rw [map_intCast,Ideal.mem_span_singleton] at hz
  exact (dvd_abs p z).mpr hz

/-- The matching univariate geometric criterion produces the rational
Bézout coprimality needed for simultaneous integer selection. -/
theorem line_coprime (P Q : Polynomial ℤ)
    (empty : ∀ (K : Type) [Field K] [CharZero K] (t : K),
      P.eval₂ (Int.castRingHom K) t=0 → Q.eval₂ (Int.castRingHom K) t=0 → False) :
    IsCoprime (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ)) := by
  let P' := P.map (Int.castRingHom ℚ)
  let Q' := Q.map (Int.castRingHom ℚ)
  let I : Ideal (Polynomial ℚ) := Ideal.span {P'} ⊔ Ideal.span {Q'}
  have value {K : Type} [Field K] [CharZero K] (f : Polynomial ℚ →+* K) (T : Polynomial ℤ) :
      f (T.map (Int.castRingHom ℚ)) = T.eval₂ (Int.castRingHom K) (f Polynomial.X) := by
    induction T using Polynomial.induction_on' with
    | add T S ht hs => simp only [map_add,Polynomial.eval₂_add,Polynomial.map_add,ht,hs]
    | monomial m a =>
      rw [Polynomial.map_monomial,←Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp [Polynomial.eval₂_monomial]
  obtain ⟨z,zn,iz⟩ := integer_in_ideal I (by
    intro K _ _ f ker
    apply empty K (f Polynomial.X)
    · rw [← value]; exact ker P' (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    · rw [← value]; exact ker Q' (Ideal.mem_sup_right (Ideal.subset_span (by simp))))
  apply (Ideal.sup_eq_top_iff_isCoprime P' Q').mp
  apply Ideal.eq_top_of_isUnit_mem (I:=I) iz
  have u : IsUnit (z:ℚ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast zn)
  simpa using u.map (Polynomial.C : ℚ →+* Polynomial ℚ)

/-- A single integer polynomial in the level controls all parameter fibers as
soon as every common geometric zero has algebraic level. -/
theorem exceptional_levels {A : Type u} [CommRing A] (old new level : A)
    (algebraic : ∀ (K : Type u) [Field K] [CharZero K] (e : A →+* K),
      e old=0 → e new=0 → IsAlgebraic ℤ (e level)) :
    ∃ B : Polynomial ℤ, B≠0 ∧ ∀ (eval : A →+* ℤ) (p : ℤ),
      p∣eval old → p∣eval new → p∣B.eval (eval level) := by
  classical
  let I : Ideal A := Ideal.span {old,new}
  let ev := (Polynomial.aeval (R:=ℤ) level).toRingHom
  have obtainB : ∃ B : Polynomial ℤ, B≠0 ∧ ev B∈I := by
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
    obtain ⟨B,bn,root⟩ := algebraic K f (zero _ (Ideal.subset_span (by simp)))
      (zero _ (Ideal.subset_span (by simp)))
    have hom (q : Polynomial ℤ) : f (ev q)=Polynomial.aeval (R:=ℤ) (f level) q := by
      induction q using Polynomial.induction_on' with
      | add q r hq hr => simp only [map_add,hq,hr]
      | monomial m z => rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp [ev]
    have hr : f (ev B)=0 := (hom B).trans root
    have hinj := IsFractionRing.injective R K
    have hz : Ideal.Quotient.mk P (ev B)=0 := hinj (by simpa [f] using hr)
    exact Set.disjoint_left.mp away (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      ⟨B,mem_nonZeroDivisors_iff_ne_zero.mpr bn,rfl⟩
  obtain ⟨B,bn,mem⟩ := obtainB
  refine ⟨B,bn,?_⟩
  intro e p po pn
  let J : Ideal ℤ := Ideal.span {p}
  have inc : I≤J.comap e := by
    apply Ideal.span_le.mpr
    intro a ha
    change e a∈Ideal.span {p}
    rw [Ideal.mem_span_singleton]
    rcases (Set.mem_insert_iff.mp ha) with rfl|h
    · exact po
    · exact (Set.mem_singleton_iff.mp h) ▸ pn
  have h := inc mem
  change e (ev B)∈Ideal.span {p} at h
  rw [Ideal.mem_span_singleton] at h
  have hom (q : Polynomial ℤ) : e (ev q)=q.eval (e level) := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simp only [map_add,Polynomial.eval_add,hq,hr]
    | monomial m z => rw [←Polynomial.C_mul_X_pow_eq_monomial]; simp [ev]
  exact hom B ▸ h

#print axioms exceptional_levels
#print axioms line_coprime
#print axioms integer_in_ideal
#print axioms conic_bound

end ThreeCubesResearch.CubicGapIntegralElimination
