import HBMTranslatedHeckeGlobalContinuation

/-! Reflection of the genuine real-character Hecke continuation across
the real axis, obtained directly from its radial Mellin formula. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGlobalConjugation
open NumberField Complex Set MeasureTheory Finset HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeEvenLift HBMTranslatedHeckeGlobalContinuation
  HBMTranslatedHeckeClassContinuation HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckeRadialUnfold
  HBMTranslatedHeckeTentMellin
open scoped Classical nonZeroDivisors ComplexConjugate
variable {K : Type*} [Field K] [NumberField K]

theorem positive_power {x : ℝ} (xp : 0<x) (s : ℂ) : (x:ℂ)^(conj s)=conj ((x:ℂ)^s) := by
  have a : (x:ℂ).arg≠Real.pi := by rw [Complex.arg_ofReal_of_nonneg xp.le];exact Real.pi_pos.ne
  simpa using Complex.cpow_conj (x:ℂ) s a

theorem real_ideal (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (real : ν^2=1) (I : NZ K) : conj (idealValue Q ν I)=idealValue Q ν I := by
  unfold idealValue;split
  · let v:=ν (FractionalIdeal.mk0 K I)
    have vv : v^2=1 := by change ν (FractionalIdeal.mk0 K I)^2=1;rw [←MonoidHom.pow_apply,real];rfl
    have h : (value v)^2=1 := by rw [pow_two,←value_mul,←pow_two,vv];simp [value]
    rcases sq_eq_one_iff.1 h with h|h
    · change conj (value v)=value v;rw [h,map_one]
    · change conj (value v)=value v;rw [h,map_neg,map_one]
  · exact map_zero _

theorem mellin_real (F : ℝ→ℂ) (re : ∀ x,conj (F x)=F x) (s : ℂ) : mellin F (conj s)=conj (mellin F s) := by
  unfold mellin;rw [←integral_conj]
  apply integral_congr_ae
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards with x hx
  change (x:ℂ)^(conj s-1)*F x=conj ((x:ℂ)^(s-1)*F x)
  rw [show conj s-1=conj (s-1) by simp,positive_power (show 0<x from hx),map_mul,re]

theorem factors (s : ℂ) : factor (conj s)=conj (factor s) := by
  simp [factor,←map_neg,Complex.exp_conj,Complex.conj_ofNat]

theorem reflection (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (real : ν^2=1) (s : ℂ) : global Q ν (conj s)=conj (global Q ν s) := by
  unfold global;rw [map_sum];apply sum_congr rfl;intro c _
  let J:=anchor c
  let a:=idealValue Q ν
  have r (x : ℝ) : conj (count J a x)=count J a x := by
    unfold count;rw [Complex.conj_tsum]
    apply tsum_congr;intro I
    unfold weights;rw [map_mul,real_ideal Q ν real,Complex.conj_ofReal]
  have no : 0<(norm K J:ℝ) := by exact_mod_cast positive J
  have p (z : ℂ) : (norm K J:ℂ)^conj z=conj ((norm K J:ℂ)^z) := by simpa using positive_power no z
  change continuation J a (conj s)=conj (continuation J a s)
  unfold continuation
  rw [show -3*conj s=conj (-3*s) by simp [Complex.conj_ofNat],show -conj s=conj (-s) by simp,mellin_real _ r,p,factors,map_div₀,map_mul]

#print axioms reflection
end ThreeCubesResearch.HBMTranslatedHeckeGlobalConjugation
