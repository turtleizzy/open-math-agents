import HBMTranslatedHeckeGlobalFilteredVolume
import HBMTranslatedHeckeVolumeRigidity
import HBMTranslatedHeckeAllScaleBound

/-! Global cancellation for every genuine Hecke lift detected on an
ideal of norm coprime to the period, including arbitrary class and unit harmonics. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGlobalHarmonicSaving
open NumberField NumberField.Units Finset HBMTranslatedIdealCounting HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeWeight HBMTranslatedHeckeGlobalRadialDilation
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeIdealSublattice
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem trivial (deg : Module.finrank ℚ K=3) : ∃ C : ℝ,0≤C ∧ ∀ (f : NZ K→ℂ), (∀ I,‖f I‖≤1) →
    ∀ Y : ℝ,0<Y → ‖all f Y‖≤C*Y^3 := by
  obtain ⟨C,cp,count⟩:=HBMTranslatedHeckeAllScaleBound.trivial deg
  let h (c : ClassGroup (𝓞 K)):=scale (anchor c)
  have hp (c : ClassGroup (𝓞 K)) : 0<h c:=Real.exp_pos _
  refine ⟨∑ c,C*(h c)^3,sum_nonneg (fun c _ => mul_nonneg cp (pow_nonneg (hp c).le _)),?_⟩
  intro f un Y yp
  rw [classes deg f yp]
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply sum_le_sum;intro c _
  exact (count (anchor c) f un (h c*Y) (mul_pos (hp c) yp)).trans_eq (by ring)

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ C : ℝ,0≤C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),
      let f:=amplitude (modulus (K:=K) q).val ν
      (∃ A : NZ K,q.Coprime (norm K A) ∧ f A≠1) →
      ∀ Y : ℝ,0<Y → ‖all f Y‖≤C*q*(1+‖t‖)*Y^2 := by
  obtain ⟨C,cp,vol⟩:=HBMTranslatedHeckeGlobalFilteredVolume.volume deg
  obtain ⟨D,dp,easy⟩:=trivial deg
  refine ⟨max C D,cp.trans (le_max_left _ _),?_⟩
  intro q inst ql χ t ν r f ex Y yp
  have qp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  by_cases qy : (q:ℝ)≤Y
  · obtain ⟨M,meas⟩:=vol q ql χ t ν r
    have one : norm K (1:NZ K)=1 := Ideal.absNorm.map_one
    have gross (Z : ℝ) (gz : (q:ℝ)≤Z) : ‖all f Z-M*(Z:ℂ)^3‖≤C*q*(1+‖t‖)*Z^2 := by
      simpa only [one,ite_true,one_dvd,mul_one,Nat.cast_one,div_one] using
        meas 1 (by simp [one]) Z (by simpa [one] using gz)
    obtain ⟨A,co,nf⟩:=ex
    let m:=norm K A
    have mp : (0:ℝ)< m := by exact_mod_cast positive A
    have pow : (scale A:ℂ)^3=(m:ℂ) := by exact_mod_cast scale_pow A
    let B (Z : ℝ):=all (fun I => if A∣I then f I else 0) Z
    have zero : M=0 := by
      apply HBMTranslatedHeckeVolumeRigidity.vanish_after (fun Z => all f Z) B
        (M:=M) (k:=scale A) (phase:=f A) (Real.exp_pos _) nf gross
        (T:=(q:ℝ)) (U:=(q:ℝ)*m) (D:=C*q*m*(1+‖t‖))
      · intro Z gz;rw [pow];exact meas A co Z gz
      · intro Z zp;exact dilation deg f A zp
    have u:=gross Y qy;rw [zero,zero_mul,sub_zero] at u
    exact u.trans (by gcongr;exact le_max_left _ _)
  · have un (I : NZ K) : ‖f I‖≤1:=HBMTranslatedHeckeClassContinuation.unit _ ν I
    have bd:=easy f un Y yp
    have yy : Y≤q:=le_of_not_ge qy
    have f1 : 1≤1+‖t‖ := by linarith [norm_nonneg t]
    calc
      _ ≤ D*Y^3 := bd
      _ = D*Y*1*Y^2 := by ring
      _ ≤ _ := by gcongr;exact le_max_right _ _

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeGlobalHarmonicSaving
