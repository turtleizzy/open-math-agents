import HBMTranslatedHeckeIdealPhaseDilation
import HBMTranslatedHeckeGlobalContinuation

/-! The same norm window in all ideal classes. Divisibility by any ideal
then acts by its actual norm scale, independently of its class. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGlobalRadialDilation
open NumberField Finset HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeIdealSublattice
  HBMTranslatedHeckeGlobalContinuation
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def window (Y : ℝ) (I : NZ K) := HBMTranslatedHeckeRadialNorm.radial (J:=(1:NZ K)) Y I

def all (f : NZ K→ℂ) (Y : ℝ) := ∑' I : NZ K,f I*(window Y I:ℂ)

theorem fixed_window (deg : Module.finrank ℚ K=3) (J I : NZ K) {Y : ℝ} (yp : 0<Y) :
    HBMTranslatedHeckeRadialNorm.radial (J:=J) (scale J*Y) I=window Y I := by
  have jn : (norm K J:ℝ)≠0 := by exact_mod_cast (positive J).ne'
  have iN : (norm K I:ℝ)≠0 := by exact_mod_cast (positive I).ne'
  have one : norm K (1:NZ K)=1 := Ideal.absNorm.map_one
  unfold window HBMTranslatedHeckeRadialNorm.radial
  rw [one,deg];push_cast;rw [one_mul,Real.log_mul jn iN,Real.log_mul (show scale J≠0 from (Real.exp_pos _).ne') yp.ne']
  rw [scale,Real.log_exp];ring_nf

theorem classes (deg : Module.finrank ℚ K=3) (f : NZ K→ℂ) {Y : ℝ} (yp : 0<Y) :
    all f Y=∑ c : ClassGroup (𝓞 K),count (anchor c) f (scale (anchor c)*Y) := by
  let a (I : NZ K):=f I*(window Y I:ℂ)
  have ab : Summable a := by
    apply summable_of_ne_finset_zero (s:=below K (cutoff (K:=K) Y));intro I off
    have bad : ¬norm K I≤cutoff (K:=K) Y := by intro h;exact off ((mem_below I).2 h)
    have z : window Y I=0 := by by_contra nz;exact bad (limited (1:NZ K) Y I nz)
    simp [a,z]
  have h:=(ab.hasSum.tsum_fiberwise ClassGroup.mk0).tsum_eq
  rw [tsum_fintype] at h
  change (∑' I,a I)=_
  rw [←h];apply sum_congr rfl;intro c _
  unfold count
  simp only [weights,fixed_window deg _ _ yp]
  change _=∑' I : {I : NZ K // ClassGroup.mk0 I=(ClassGroup.mk0 (anchor c))⁻¹},a I.val
  rw [anchor_class];rfl

theorem dilation (deg : Module.finrank ℚ K=3) (f : NZ K→*ℂ) (A : NZ K) {Y : ℝ} (yp : 0<Y) :
    all (fun I => if A∣I then f I else 0) Y=f A*all f (Y/scale A) := by
  let U (I : NZ K):=(if A∣I then f I else 0)*(window Y I:ℂ)
  have sup : Function.support U⊆{I : NZ K | A∣I} := by
    intro I h;by_contra no;change ¬A∣I at no;exact h (by simp [U,no])
  change (∑' I,U I)=f A*_
  rw [←tsum_subtype_eq_of_support_subset sup]
  change (∑' I : {I : NZ K // A∣I},U I.val)=_
  calc
    _ = ∑' I : NZ K,U (A*I) := ((Equiv.dvd A).tsum_eq (fun V => U V.val)).symm
    _ = _ := ?_
  unfold all;rw [←tsum_mul_left]
  apply tsum_congr;intro I
  dsimp only [U];rw [if_pos (dvd_mul_right _ _),map_mul,mul_assoc];unfold window
  rw [HBMTranslatedHeckeIdealSublattice.radial deg 1 A I yp]

#print axioms classes
#print axioms dilation
end ThreeCubesResearch.HBMTranslatedHeckeGlobalRadialDilation
