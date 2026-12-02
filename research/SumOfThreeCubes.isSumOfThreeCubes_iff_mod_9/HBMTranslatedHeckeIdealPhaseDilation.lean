import HBMTranslatedHeckeIdealSublattice
import HBMTranslatedHeckeRadialContinuity
import HBMTranslatedHeckeWeight

/-! Exact rescaling of ideal counts cut out by an arbitrary nonzero principal divisor. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeIdealPhaseDilation
open NumberField HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeIdealSublattice
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def multiply (J A : NZ K) (ha : ClassGroup.mk0 A=1) :
    ClassIdeals K J≃{I : ClassIdeals K J // A∣I.val} :=
  Equiv.ofBijective (fun I => ⟨⟨A*I.val,by rw [map_mul,ha,one_mul,I.property]⟩,dvd_mul_right _ _⟩)
    ⟨fun I V h => Subtype.ext (mul_left_cancel (congrArg (fun x => x.val.val) h)),
    fun ⟨⟨I,cl⟩,d⟩ => by
      obtain ⟨B,eq⟩:=d
      change I=A*B at eq
      have cb : ClassGroup.mk0 B=(ClassGroup.mk0 J)⁻¹ := by rw [eq,map_mul,ha,one_mul] at cl;exact cl
      exact ⟨⟨B,cb⟩,Subtype.ext (Subtype.ext eq.symm)⟩⟩

theorem dilation (deg : Module.finrank ℚ K=3) (J A : NZ K) (ha : ClassGroup.mk0 A=1)
    (f : NZ K→*ℂ) {Y : ℝ} (yp : 0<Y) :
    count J (fun I => if A∣I then f I else 0) Y=f A*count J f (Y/scale A) := by
  let U:=fun I : ClassIdeals K J => weights J Y (fun V : NZ K => if A∣V then f V else 0) I
  have sup : Function.support U⊆{I : ClassIdeals K J | A∣I.val} := by
    intro I inS;by_contra no
    change ¬A∣I.val at no
    exact inS (by simp [U,weights,no])
  change (∑' I : ClassIdeals K J,U I)=f A*(∑' I : ClassIdeals K J,weights J (Y/scale A) f I)
  rw [←tsum_subtype_eq_of_support_subset sup]
  change (∑' I : {I : ClassIdeals K J // A∣I.val},U I.val)=_
  calc
    _ = ∑' I : ClassIdeals K J,U ((multiply J A ha I).val) := ((multiply J A ha).tsum_eq (fun I => U I.val)).symm
    _ = _ := ?_
  rw [←tsum_mul_left]
  apply tsum_congr;intro I
  change (if A∣A*I.val then f (A*I.val) else 0)*(HBMTranslatedHeckeRadialNorm.radial (J:=J) Y (A*I.val):ℂ)=_
  rw [if_pos (dvd_mul_right _ _),f.map_mul,HBMTranslatedHeckeIdealSublattice.radial deg J A I.val yp]
  unfold weights
  ring

#print axioms dilation
end ThreeCubesResearch.HBMTranslatedHeckeIdealPhaseDilation
