import HBMTranslatedHeckeRadialUnfold
import HBMTranslatedHeckeOdd

/-! In odd degree exactly half of the generator mass of every integral
ideal lies in the positive norm chamber, independently of the ideal. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeHalfOrbit
open NumberField NumberField.Units NumberField.mixedEmbedding HBMTranslatedClassRepresentatives
  HBMTranslatedIdealCounting HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass
  HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeRadialUnfold HBMTranslatedHeckeTentCutoff Finset
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

def flip : Nonzero J ≃ Nonzero J where
  toFun x := ⟨-x.val,neg_ne_zero.2 x.prop⟩
  invFun x := ⟨-x.val,neg_ne_zero.2 x.prop⟩
  left_inv x := Subtype.ext (neg_neg _)
  right_inv x := Subtype.ext (neg_neg _)

theorem flip_class (x : Nonzero J) : target J (flip J x)=target J x := by
  apply Subtype.ext;apply mul_left_cancel (a:=J)
  change J*associatedIdeal J _=J*associatedIdeal J _
  rw [generated,generated];apply Subtype.ext
  change Ideal.span {-x.val.val}=Ideal.span {x.val.val}
  simp

theorem flip_mass (x : Nonzero J) : mass J (flip J x)=mass J x := by
  apply congrArg window
  funext i
  rw [coord,coord,centered,centered]
  have v (w : InfinitePlace K) (a : K) : w (-a)=w a := by
    rw [←w.norm_embedding_eq,←w.norm_embedding_eq,map_neg,_root_.norm_neg]
  rw [show (fieldUnit J (flip J x):K)= -(fieldUnit J x:K) from rfl]
  simp only [v]

theorem norm_neg (odd : Odd (Module.finrank ℚ K)) (a : K) : Algebra.norm ℚ (-a)= -Algebra.norm ℚ a := by
  have neg : Algebra.norm ℚ (-1:K)=-1 := by
    rw [←show algebraMap ℚ K (-1)=-1 by simp,Algebra.norm_algebraMap,odd.neg_one_pow]
  rw [←neg_one_mul,map_mul,neg,neg_one_mul]

def positiveMass (x : Nonzero J) : ℝ :=
  if 0<Algebra.norm ℚ (x.val.val:K) then mass J x else 0

theorem pair (odd : Odd (Module.finrank ℚ K)) (x : Nonzero J) :
    positiveMass J x+positiveMass J (flip J x)=mass J x := by
  have nz : Algebra.norm ℚ (x.val.val:K)≠0 := by
    rw [Ne,Algebra.norm_eq_zero_iff];exact_mod_cast x.prop
  have neg : Algebra.norm ℚ ((flip J x).val.val:K)= -Algebra.norm ℚ (x.val.val:K) := norm_neg odd _
  rw [positiveMass,positiveMass,neg,flip_mass]
  rcases nz.lt_or_gt with h|h <;> simp [h,h.not_gt,h.not_lt]

def fiberFlip (I : ClassIdeals K J) :
    {x : Nonzero J // target J x=I}≃{x : Nonzero J // target J x=I} where
  toFun x := ⟨flip J x.val,(flip_class J x.val).trans x.prop⟩
  invFun x := ⟨(flip J).symm x.val,(flip_class J x.val).trans x.prop⟩
  left_inv x := Subtype.ext ((flip J).symm_apply_apply _)
  right_inv x := Subtype.ext ((flip J).apply_symm_apply _)

theorem mass_nonneg (x : Nonzero J) : 0 ≤ mass J x := by
  unfold mass window;exact Finset.prod_nonneg (fun i _ => (tent_bounded _).1)

theorem paired_sum {E : Type*} (j : E≃E) (m f : E→ℝ) {S : ℝ}
    (h : ∑' x,m x=S) (af : Summable f) (pairing : ∀ x,f x+f (j x)=m x) :
    HasSum f (S/2) := by
  apply af.hasSum_iff.2
  have aft : Summable (fun x => f (j x)) := j.summable_iff.2 af
  have b : (∑' x,f x)+(∑' x,f x)=S := calc
    _ = (∑' x,f x)+(∑' x,f (j x)) := congrArg ((∑' x,f x)+·) (j.tsum_eq f).symm
    _ = ∑' x,(f x+f (j x)) := (af.tsum_add aft).symm
    _ = ∑' x,m x := tsum_congr pairing
    _ = S := h
  exact (eq_div_iff (two_ne_zero' ℝ)).2 (by rw [mul_two];exact b)

theorem half (odd : Odd (Module.finrank ℚ K)) (I : ClassIdeals K J) :
    HasSum (fun x : {x : Nonzero J // target J x=I} => positiveMass J x.val)
      ((torsionOrder K:ℝ)/2) := by
  let E := {x : Nonzero J // target J x=I}
  let m (x : E) := mass J x.val
  let f (x : E) := positiveMass J x.val
  have s : ∑' x : E,m x=(torsionOrder K:ℝ) := fiber_mass J I
  have ab : Summable m := by
    by_contra h
    have nz : (torsionOrder K:ℝ)≠0 := by exact_mod_cast torsionOrder_ne_zero K
    exact (s.trans_ne nz) (tsum_eq_zero_of_not_summable h)
  have af : Summable f := by
    apply ab.of_nonneg_of_le
    · intro x;change 0 ≤ positiveMass J x.val;unfold positiveMass;split
      · exact mass_nonneg J x.val
      · exact le_rfl
    · intro x;change positiveMass J x.val ≤ mass J x.val;unfold positiveMass;split
      · exact le_rfl
      · exact mass_nonneg J x.val
  exact paired_sum (fiberFlip J I) m f s af (fun x => pair J odd x.val)

#print axioms half
end ThreeCubesResearch.HBMTranslatedHeckeHalfOrbit
