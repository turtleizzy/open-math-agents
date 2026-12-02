import HBMTranslatedHeckeRadialUnfold

/-! The generator filter in a fixed ideal class has exactly the norm
index of the multiplying ideal and is equivalent to ideal divisibility. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeIdealSublattice
open NumberField HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeGeneratorOrbits
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem index (J A : NZ K) :
    (J.val*A.val).toAddSubgroup.relIndex J.val.toAddSubgroup=norm K A := by
  have h := AddSubgroup.relIndex_mul_index (show (J.val*A.val).toAddSubgroup≤J.val.toAddSubgroup from Ideal.mul_le_left)
  rw [←Ideal.absNorm_eq_index,←Ideal.absNorm_eq_index,map_mul,mul_comm J.val.absNorm] at h
  exact Nat.eq_of_mul_eq_mul_right (positive J) h

theorem membership (J A : NZ K) (x : Nonzero J) :
    x.val.val∈J.val*A.val ↔ A∣(target J x).val := by
  have h : x.val.val∈J.val*A.val ↔ J*A∣span J x := by
    rw [nonZeroDivisors_dvd_iff_dvd_coe,Ideal.dvd_iff_le]
    exact (Ideal.span_singleton_le_iff_mem _).symm
  rw [h,←generated]
  change J*A∣J*associatedIdeal J x ↔ A∣associatedIdeal J x
  constructor
  · rintro ⟨V,h⟩;exact ⟨V,mul_left_cancel (by simpa only [mul_assoc] using h)⟩
  · rintro ⟨V,h⟩;exact ⟨V,by rw [h,mul_assoc]⟩

def scale (A : NZ K) : ℝ := Real.exp (Real.log (norm K A)/3)

theorem scale_pow (A : NZ K) : (scale A)^3=(norm K A:ℝ) := by
  rw [scale,←Real.exp_nat_mul];push_cast
  rw [show (3:ℝ)*(Real.log (norm K A)/3)=Real.log (norm K A) by ring,Real.exp_log]
  exact_mod_cast positive A

theorem radial (deg : Module.finrank ℚ K=3) (J A I : NZ K) {Y : ℝ} (yp : 0<Y) :
    HBMTranslatedHeckeRadialNorm.radial (J:=J) Y (A*I)=HBMTranslatedHeckeRadialNorm.radial (J:=J) (Y/scale A) I := by
  have jn : (norm K J:ℝ)≠0 := by exact_mod_cast (positive J).ne'
  have an : (norm K A:ℝ)≠0 := by exact_mod_cast (positive A).ne'
  have iN : (norm K I:ℝ)≠0 := by exact_mod_cast (positive I).ne'
  have n : norm K (A*I)=norm K A*norm K I := Ideal.absNorm.map_mul _ _
  unfold HBMTranslatedHeckeRadialNorm.radial;rw [n,deg]
  congr 1
  push_cast
  rw [Real.log_mul jn (mul_ne_zero an iN),Real.log_mul an iN,Real.log_mul jn iN,
    Real.log_div yp.ne' (show scale A≠0 from (Real.exp_pos _).ne'),show Real.log (scale A)=Real.log (norm K A)/3 from Real.log_exp _]
  ring

#print axioms index
#print axioms membership
#print axioms radial
end ThreeCubesResearch.HBMTranslatedHeckeIdealSublattice
