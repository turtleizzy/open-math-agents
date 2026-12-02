import CubicGapExceptionalApproximation
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! Simultaneous rational approximation at the real place and any finite
list of distinct p-adic places, using their concrete completions. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapRationalPlaces

abbrev Place := Option Nat.Primes

def fieldAt : Place → Type
  | none => ℝ
  | some p => @Padic p.val ⟨p.property⟩

instance fieldAtNorm (p : Place) : NormedField (fieldAt p) := by
  cases p with
  | none => exact Real.normedField
  | some p => let : Fact p.val.Prime := ⟨p.property⟩; exact inferInstanceAs (NormedField ℚ_[p.val])

instance fieldAtCharZero (p : Place) : CharZero (fieldAt p) := by
  cases p with
  | none => exact inferInstanceAs (CharZero ℝ)
  | some p => let : Fact p.val.Prime := ⟨p.property⟩; exact inferInstanceAs (CharZero ℚ_[p.val])

def hom (p : Place) := Rat.castHom (fieldAt p)

def absAt (p : Place) : AbsoluteValue ℚ ℝ where
  toFun x := ‖hom p x‖
  map_mul' _ _ := by rw [map_mul,norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' x := by simp [hom]
  add_le' x y := by rw [map_add]; apply norm_add_le

private theorem real_eq (x : ℚ) : absAt none x=|(x:ℝ)| := rfl

private theorem finite_eq (p : Nat.Primes) (x : ℚ) : absAt (some p) x=(padicNorm p.val x:ℝ) := by
  let : Fact p.val.Prime := ⟨p.property⟩
  exact Padic.eq_padicNorm x

private theorem small (p : Nat.Primes) : absAt (some p) (p.val:ℚ)<1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  rw [finite_eq]; exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p:=p.val)

private theorem one_other {p q : Nat.Primes} (ne : p≠q) : absAt (some p) (q.val:ℚ)=1 := by
  let : Fact p.val.Prime := ⟨p.property⟩
  let : Fact q.val.Prime := ⟨q.property⟩
  rw [finite_eq]; exact_mod_cast padicNorm.padicNorm_of_prime_of_ne (fun e => ne (Subtype.ext e))

private theorem big (p : Nat.Primes) : 1<absAt none (p.val:ℚ) := by
  rw [real_eq]; push_cast; rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast p.property.one_lt

private theorem nontrivial (i : Place) : (absAt i).IsNontrivial := by
  rcases i with _|p
  · exact ⟨2,by norm_num,by norm_num [real_eq]⟩
  · exact ⟨p.val,by exact_mod_cast p.property.ne_zero,(small p).ne⟩

private theorem pairwise : Pairwise fun p q : Place => ¬(absAt p).IsEquiv (absAt q) := by
  intro p q ne h
  rcases p with _|p <;> rcases q with _|q
  · exact ne rfl
  · exact (not_lt_of_gt (big q)) (h.lt_one_iff.mpr (small q))
  · exact (not_lt_of_gt (big p)) (h.lt_one_iff.mp (small p))
  · have z := h.lt_one_iff.mp (small p)
    rw [one_other (fun eq => ne (congrArg some eq.symm))] at z
    exact lt_irrefl _ z

/-- Concrete rational weak approximation in arbitrary distinct places. -/
theorem dense {ι : Type*} [Finite ι] (w : ι→Place) (unique : Function.Injective w) :
    DenseRange (fun x : ℚ => fun i => hom (w i) x) := by
  let v := fun i => absAt (w i)
  have all := AbsoluteValue.denseRange_algebraMap_pi (v:=v) (fun i => nontrivial (w i))
    (fun i j ne => pairwise (fun eq => ne (unique eq)))
  let cast := fun i (x : WithAbs (v i)) => hom (w i) ((WithAbs.equiv (v i)) x)
  have cont (i : ι) : Continuous (cast i) := by
    apply Isometry.continuous
    exact AddMonoidHomClass.isometry_of_norm ((hom (w i)).comp (WithAbs.equiv (v i)).toRingHom) (fun _ => rfl)
  have denseAt (i : ι) : DenseRange (cast i) := by
    have d (p : Place) : DenseRange (hom p) := by
      rcases p with _|p
      · exact Rat.denseRange_cast (𝕜:=ℝ)
      · let : Fact p.val.Prime := ⟨p.property⟩
        exact Padic.denseRange_ratCast p.val
    apply (d _).mono
    rintro y ⟨x,rfl⟩
    exact ⟨(WithAbs.equiv (v i)).symm x,congrArg (hom (w i)) ((WithAbs.equiv (v i)).apply_symm_apply x)⟩
  have all' := (DenseRange.piMap denseAt).comp all (by
    apply continuous_pi; intro i
    exact (cont i).comp (continuous_apply i))
  exact all'

#print axioms dense
end ThreeCubesResearch.CubicGapRationalPlaces
