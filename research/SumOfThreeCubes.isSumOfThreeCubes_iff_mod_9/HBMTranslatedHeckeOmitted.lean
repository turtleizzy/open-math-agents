import HBMTranslatedHeckeSmoothExhaust
import HBMTranslatedHeckeMertens

/-! Uniform loss in the principal prime-ideal series from all primes
of an arbitrary nonzero modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeOmitted
open Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckeMertens HBMTranslatedHeckeSmoothExhaust HBMTranslatedIdealHarmonic
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def excluded (Q : NZ K) : Finset (PrimeIdeals K) := (factors Q).toFinset

theorem all_bad (Q : NZ K) (P : PrimeIdeals K) (bad : P.val.val⊔Q.val≠⊤) : P∈excluded Q := by
  by_contra out
  have f := congrArg (Submonoid.subtype (NZ K)) (exists_factors Q).choose_spec
  change (Submonoid.subtype (NZ K)) (((factors Q).map Subtype.val).prod)=Q.val at f
  rw [map_multiset_prod,Multiset.map_map] at f
  apply bad;rw [←f]
  apply Ideal.sup_multiset_prod_eq_top
  intro p hp
  obtain ⟨P',inF,rfl⟩ := Multiset.mem_map.1 hp
  apply P.property.coprime_of_ne P'.property
  intro eq
  apply out
  rw [show P=P' from Subtype.ext (Subtype.ext eq)]
  exact Multiset.mem_toFinset.2 inF

theorem card_excluded (Q : NZ K) : (excluded Q).card≤Nat.log 2 (norm K Q) := by
  let N : NZ K→*ℕ := Ideal.absNorm.toMonoidHom.comp (Submonoid.subtype (NZ K))
  have nm := congrArg N (exists_factors Q).choose_spec
  change N (((factors Q).map Subtype.val).prod)=norm K Q at nm
  rw [map_multiset_prod,Multiset.map_map] at nm
  have lower (F : Multiset (PrimeIdeals K)) : 2^F.card≤(F.map (N ∘ Subtype.val)).prod := by
    induction F using Multiset.induction with
    | empty => simp
    | cons P F ih =>
      simp only [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ,Function.comp_apply]
      rw [mul_comm]
      exact Nat.mul_le_mul (norm_gt_one P) ih
  exact (Multiset.toFinset_card_le _).trans <| Nat.le_log_of_pow_le (by decide) (nm ▸ lower _)

theorem loss (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ,0≤C ∧ ∀ (Q : NZ K) (R : ℕ),0<R → ∀ x : ℝ,1≤x →
      (∑ P∈excluded Q,power x P)≤2*C*(Nat.log 2 R+1)+(Nat.log 2 (norm K Q):ℝ)/R := by
  obtain ⟨C,cn,count⟩ := counting K
  refine ⟨C,cn,?_⟩
  intro Q R rp x hx
  let U := excluded Q
  let A := U.filter fun P => norm K P.val≤R
  let B := U.filter fun P => ¬norm K P.val≤R
  have summ : (∑ P∈A,power x P)+(∑ P∈B,power x P)=∑ P∈U,power x P :=
    sum_filter_add_sum_filter_not _ _ _
  rw [←summ]
  apply add_le_add
  · have sub : A.image Subtype.val⊆below K R := by
      rintro I hi;obtain ⟨P,hp,rfl⟩ := mem_image.1 hi;exact (mem_below _).2 (mem_filter.1 hp).2
    calc
      _ ≤ ∑ P∈A,1/(norm K P.val:ℝ) := sum_le_sum (fun P _ => by simpa [one_div] using (control P hx).2.1)
      _ = ∑ I∈A.image Subtype.val,1/(norm K I:ℝ) := (sum_image (f:=fun I : NZ K => 1/(norm K I:ℝ)) Subtype.val_injective.injOn).symm
      _ ≤ ∑ I∈below K R,1/(norm K I:ℝ) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
      _ ≤ _ := reciprocal K C count R
  · have size : B.card≤Nat.log 2 (norm K Q) := (card_le_card (filter_subset _ _)).trans (card_excluded Q)
    calc
      _ ≤ ∑ _P∈B,1/(R:ℝ) := by
        apply sum_le_sum;intro P hp
        have h : R≤norm K P.val := (lt_of_not_ge (mem_filter.1 hp).2).le
        apply (control P hx).2.1.trans
        rw [←one_div];exact one_div_le_one_div_of_le (by exact_mod_cast rp) (by exact_mod_cast h)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv,one_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

#print axioms loss
end ThreeCubesResearch.HBMTranslatedHeckeOmitted
