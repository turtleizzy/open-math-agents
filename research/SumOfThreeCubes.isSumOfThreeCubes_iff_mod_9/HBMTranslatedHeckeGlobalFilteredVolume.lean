import HBMTranslatedHeckeFilteredClassVolume
import HBMTranslatedHeckeGlobalRadialDilation

/-! The global angular coefficient of the common norm window. Filtering
by an ideal of index coprime to the period divides that coefficient by its norm. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGlobalFilteredVolume
open NumberField NumberField.Units Complex Finset HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeRadialContinuity
  HBMTranslatedHeckeWeight HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeGlobalRadialDilation
  HBMTranslatedHeckeIdealSublattice
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem volume (deg : Module.finrank ℚ K=3) :
    ∃ C : ℝ,0≤C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),∃ M : ℂ,∀ (A : NZ K),
      q.Coprime (HBMTranslatedIdealCounting.norm K A) → ∀ (Y : ℝ),(q:ℝ)*HBMTranslatedIdealCounting.norm K A≤Y →
      ‖all (fun I => if A∣I then amplitude (modulus (K:=K) q).val ν I else 0) Y-
        (M/(HBMTranslatedIdealCounting.norm K A:ℂ))*(Y:ℂ)^3‖≤C*q*(HBMTranslatedIdealCounting.norm K A)*(1+‖t‖)*Y^2 := by
  let J (c : ClassGroup (𝓞 K)):=anchor c
  let h (c : ClassGroup (𝓞 K)):=scale (J c)
  have h1 (c : ClassGroup (𝓞 K)) : 1≤h c := by
    apply Real.one_le_exp
    have j1 : (1:ℝ)≤HBMTranslatedIdealCounting.norm K (J c) := by exact_mod_cast positive (J c)
    exact div_nonneg (Real.log_nonneg j1) (by norm_num)
  choose C C0 each using fun c : ClassGroup (𝓞 K) => HBMTranslatedHeckeFilteredClassVolume.classes
    ((basis deg (J c)).some) deg
  refine ⟨∑ c,C c*(h c)^2,sum_nonneg (fun c _ => mul_nonneg (C0 c) (sq_nonneg _)),?_⟩
  intro q inst ql χ t ν r
  choose M good using fun c : ClassGroup (𝓞 K) => each c q ql χ t ν r
  refine ⟨∑ c,M c*(h c:ℂ)^3,?_⟩
  intro A cop Y qy
  let m:=HBMTranslatedIdealCounting.norm K A
  have qp : (0:ℝ)<q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have mp : (0:ℝ)< m := by exact_mod_cast positive A
  have yp:=(mul_pos qp mp).trans_le qy
  let f (I : NZ K):=if A∣I then amplitude (modulus (K:=K) q).val ν I else 0
  let diff (c : ClassGroup (𝓞 K)):=count (J c) f (h c*Y)-(M c/(m:ℂ))*((h c*Y:ℝ):ℂ)^3
  have eq : all f Y-(∑ c,M c*(h c:ℂ)^3)/(m:ℂ)*(Y:ℂ)^3=∑ c,diff c := by
    rw [classes deg f yp,sum_div,Finset.sum_mul,←sum_sub_distrib]
    apply sum_congr rfl;intro c _;dsimp only [diff,J,h];push_cast;ring
  change ‖all f Y-(∑ c,M c*(h c:ℂ)^3)/(m:ℂ)*(Y:ℂ)^3‖≤_
  rw [eq]
  calc
    _ ≤ ∑ c,‖diff c‖ := norm_sum_le _ _
    _ ≤ ∑ c,C c*q*m*(1+‖t‖)*(h c*Y)^2 := by
      apply sum_le_sum;intro c _
      exact good c A cop _ (qy.trans (le_mul_of_one_le_left yp.le (h1 c)))
    _ = _ := by simp only [Finset.sum_mul];apply sum_congr rfl;intro c _;ring

#print axioms volume
end ThreeCubesResearch.HBMTranslatedHeckeGlobalFilteredVolume
