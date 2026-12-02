import HBMTranslatedHeckeWeight
import HBMTranslatedHeckeClassResidue

/-! The real-axis pole of every nontrivial ordinary ideal-class
character cancels. The bound concerns the actual Euler product over
prime ideals, not a prescribed continuation. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClassCancellation
open Finset Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckeWeight HBMTranslatedHeckePositivity
  HBMTranslatedHeckePhase HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeClassResidue
  Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def classL (χ : ClassGroup (𝓞 K)→*Phase) (s : ℂ) : ℂ :=
  productValue (imprimitive ⊤ (χ.comp (ClassGroup.mk K))) s

def value (χ : ClassGroup (𝓞 K)→*Phase) : ClassGroup (𝓞 K)→*ℂ :=
  Circle.coeHom.comp (unitCircle.toMonoidHom.comp χ)

theorem class_sum (χ : ClassGroup (𝓞 K)→*Phase) (nontrivial : χ≠1) :
    ∑ C,value χ C=0 := by
  have h : ∃ C,χ C≠1 := by by_contra! h;apply nontrivial;ext C;exact h C
  obtain ⟨b,hb⟩ := h
  have hv : value χ b≠1 := by
    intro eq;apply hb;apply unitCircle.injective;apply Subtype.ext
    change ((unitCircle (χ b):Circle):ℂ)=1 at eq
    simpa only [map_one,Circle.coe_one] using eq
  refine eq_zero_of_mul_eq_self_left hv ?_
  simpa only [Finset.mul_sum,←map_mul] using (Group.mulLeft_bijective b).sum_comp (value χ)

theorem decompose (χ : ClassGroup (𝓞 K)→*Phase) {x : ℝ} (hx : 1<x) :
    classL χ x=∑ C,value χ C*classZeta C x := by
  let ν := χ.comp (ClassGroup.mk K)
  have ab : Summable (weight ⊤ ν (x:ℂ)) :=
    ((summable_ideals K hx).of_nonneg_of_le (fun I => norm_nonneg _) (absolute ⊤ ν (x:ℂ))).of_norm
  rw [classL,HBMTranslatedHeckeWeight.genuine _ _ (show 1<(x:ℂ).re from hx)]
  have h := (ab.hasSum.tsum_fiberwise ClassGroup.mk0).tsum_eq
  rw [tsum_fintype] at h
  rw [←h]
  apply sum_congr rfl;intro C _
  rw [series C hx,←tsum_mul_left]
  apply tsum_congr
  intro I
  have hI : ClassGroup.mk0 I.val=C := I.property
  change (if I.val.val⊔⊤=⊤ then ((unitCircle (χ (ClassGroup.mk K (FractionalIdeal.mk0 K I.val))):Circle):ℂ) else 0) *
    (norm K I.val:ℂ)^(-(x:ℂ))=value χ C*_
  rw [sup_top_eq,if_pos rfl,ClassGroup.mk_mk0,hI,ofReal_cpow (Nat.cast_nonneg _),ofReal_neg,ofReal_natCast]
  rfl

theorem cancellation (χ : ClassGroup (𝓞 K)→*Phase) (nontrivial : χ≠1) :
    Tendsto (fun x : ℝ => ((x:ℂ)-1)*classL χ x) (𝓝[>] 1) (𝓝 0) := by
  have lim := tendsto_finsetSum (s:=univ) fun C _ => (common C).const_mul (value χ C)
  rw [←sum_mul,class_sum χ nontrivial,zero_mul] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [decompose χ (show 1<x from hx),mul_sum]
  apply sum_congr rfl;intro C _;ring

#print axioms cancellation
end ThreeCubesResearch.HBMTranslatedHeckeClassCancellation
