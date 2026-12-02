import HBMTranslatedHeckePoleBound

/-! Every ordinary ideal class has the same residue in the real
half-line limit of its partial Dedekind zeta function. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClassResidue
open Finset Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  NumberField.InfinitePlace NumberField.Units Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

abbrev InClass (C : ClassGroup (𝓞 K)) := {I : NZ K // ClassGroup.mk0 I=C}

def upTo (C : ClassGroup (𝓞 K)) (n : ℕ) : Finset (NZ K) :=
  (below K n).filter fun I => ClassGroup.mk0 I=C

def exactNorm (C : ClassGroup (𝓞 K)) (n : ℕ) : Finset (NZ K) :=
  (upTo C n).filter fun I => norm K I=n

theorem partial_count (C : ClassGroup (𝓞 K)) (n : ℕ) :
    ∑ m∈Icc 1 n,(exactNorm C m).card=(upTo C n).card := by
  have into : Set.MapsTo (norm K) (upTo C n : Finset _) (Icc 1 n : Finset ℕ) := by
    intro I hi;exact mem_Icc.2 ⟨positive I,(mem_below I).1 (mem_filter.1 hi).1⟩
  rw [card_eq_sum_card_fiberwise into]
  apply sum_congr rfl;intro m hm
  congr 1;ext I
  simp only [exactNorm,upTo,mem_filter,mem_below]
  obtain ⟨_,le⟩ := mem_Icc.1 hm
  aesop

def residue (K : Type*) [Field K] [NumberField K] : ℝ :=
  (2^nrRealPlaces K*(2*Real.pi)^nrComplexPlaces K*regulator K) /
    (torsionOrder K*Real.sqrt |NumberField.discr K|)

def classZeta (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  LSeries (fun n => ((exactNorm C n).card:ℂ)) s

theorem common (C : ClassGroup (𝓞 K)) :
    Tendsto (fun x : ℝ => ((x:ℂ)-1)*classZeta C x) (𝓝[>] 1) (𝓝 (residue K:ℂ)) := by
  apply LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg (fun n => ((exactNorm C n).card:ℝ))
    _ (fun _ => Nat.cast_nonneg _)
  apply ((NumberField.Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C).comp tendsto_natCast_atTop_atTop).congr
  intro n
  simp only [Function.comp_apply,Nat.cast_le,←Nat.cast_sum,partial_count]
  congr 2
  let e : {I : NZ K // Ideal.absNorm I.val≤n ∧ ClassGroup.mk0 I=C} ≃ (upTo C n) :=
    Equiv.subtypeEquivRight (fun I => by simp [upTo,HBMTranslatedIdealCounting.norm])
  simpa using Nat.card_congr e

theorem series (C : ClassGroup (𝓞 K)) {x : ℝ} (hx : 1<x) :
    classZeta C x=∑' I : InClass C,(((norm K I.val:ℝ)^(-x):ℝ):ℂ) := by
  have abs := (summable_ideals K hx).subtype (fun I => ClassGroup.mk0 I=C)
  have hsum := Complex.hasSum_ofReal.2 abs.hasSum
  have hh := hsum.tsum_fiberwise (fun I : InClass C => norm K I.val)
  unfold classZeta LSeries
  refine Eq.trans ?_ hsum.tsum_eq.symm
  apply HasSum.tsum_eq
  apply hh.congr_fun
  intro n
  let A := (fun I : InClass C => norm K I.val) ⁻¹' {n}
  let e : A ≃ (exactNorm C n) :=
    { toFun := fun I => ⟨I.val.val,by
        have hi : norm K I.val.val=n := I.property
        simp [exactNorm,upTo,hi,I.val.property]⟩
      invFun := fun I => ⟨⟨I.val,(mem_filter.1 (mem_filter.1 I.property).1).2⟩,(mem_filter.1 I.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ec := Nat.card_congr e
  let _ := Fintype.ofEquiv (exactNorm C n) e.symm
  symm
  change (∑' I : A,(((norm K I.val.val:ℝ)^(-x):ℝ):ℂ))=_
  rw [tsum_fintype]
  simp_rw [show ∀ I : A,norm K I.val.val=n from fun I => I.property]
  rw [Finset.sum_const,Finset.card_univ,←Nat.card_eq_fintype_card,ec,Nat.card_eq_fintype_card,
    Fintype.card_coe,nsmul_eq_mul]
  by_cases h : n=0
  · subst n;simp [Real.zero_rpow (show -x≠0 by linarith)]
  · rw [LSeries.term_of_ne_zero h,ofReal_cpow n.cast_nonneg,ofReal_neg,ofReal_natCast,
      cpow_neg,div_eq_mul_inv]

#print axioms common
#print axioms series
end ThreeCubesResearch.HBMTranslatedHeckeClassResidue
