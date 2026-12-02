import HBMTranslatedHeckeDedekindContinuation
import HBMTranslatedHeckeMellinStripKernel

/-! Polynomial vertical growth of the pole-cleared cubic Dedekind zeta
function throughout the strip used for the zero-free region. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeDedekindGrowth
open NumberField Complex Finset HBMTranslatedIdealCounting HBMTranslatedHeckeGlobalContinuation
  HBMTranslatedHeckeClassContinuation HBMTranslatedHeckeRadialContinuity HBMTranslatedHeckePrincipalPoleMellin
  HBMTranslatedHeckeDedekindContinuation HBMTranslatedHeckeTentMellin HBMTranslatedHeckeStripBounds
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem remainder_bound (deg : Module.finrank ℚ K=3) (J : NZ K) :
    ∃ B : ℝ,0≤B ∧ ∀ s : ℂ,3/4 ≤ s.re → s.re≤2 →
      ‖mellin (remainder (count J (fun _ => 1)) (mass deg J)) (-3*s)‖≤B := by
  let F:=count J (fun _ => 1)
  let M:=mass deg J
  let G:=remainder F M
  obtain ⟨C,cp,b⟩ := (HBMTranslatedHeckePrincipalClassVolume.main (basis deg J).some).choose_spec
  obtain ⟨U,up,tr⟩ := HBMTranslatedHeckeAllScaleBound.trivial deg
  let B:=max C U
  have bp : 0≤B := cp.trans (le_max_left _ _)
  have small (y : ℝ) (yp : 0<y) (yl : y≤Real.exp (-1)) : G y=0 := by
    have y1 : y≤1 := yl.trans (Real.exp_le_one_iff.2 (by norm_num))
    dsimp only [G,remainder,F,tail];rw [at_zero J _ yp yl,Set.indicator_of_notMem (show y∉Set.Ioi 1 from not_lt_of_ge y1),sub_zero]
  have ab (y : ℝ) (yp : 0<y) : ‖G y‖≤B*y^2 := by
    by_cases h : 1<y
    · dsimp only [G,remainder,F,tail];rw [Set.indicator_of_mem (show y∈Set.Ioi 1 from h)]
      exact (b y h.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    · dsimp only [G,remainder,F,tail];rw [Set.indicator_of_notMem (show y∉Set.Ioi 1 from h),sub_zero]
      have z := tr J (fun _ => 1) (fun _ => by simp) y yp
      have c : y^3≤y^2 := by nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 (le_of_not_gt h))]
      exact z.trans (mul_le_mul (le_max_right _ _) c (by positivity) bp)
  exact ⟨B*(4*Real.exp 4),by positivity,HBMTranslatedHeckeMellinStripKernel.bound G bp small ab⟩

theorem class_bound (deg : Module.finrank ℚ K=3) (J : NZ K) :
    ∃ A : ℝ,0≤A ∧ ∀ s : ℂ,3/4 ≤ s.re → s.re≤2 → ‖regularizedClass deg J s‖≤A*(1+‖s‖)^3 := by
  obtain ⟨B,bp,est⟩:=remainder_bound deg J
  let N:ℝ:=norm K J
  let M:=mass deg J
  let A:=(B+‖M‖)*36*N^2
  have np : 1≤N := by change (1:ℝ)≤norm K J;exact_mod_cast positive J
  have op:=zero_lt_one.trans_le np
  refine ⟨A,by dsimp [A];positivity,?_⟩
  intro s lo hi
  let z:= -3*s
  have nfac : 1≤N^2*‖(norm K J:ℂ)^(-s)‖ := by
    rw [Complex.norm_natCast_cpow_of_pos (positive J),Complex.neg_re]
    change 1≤N^2*N^(-s.re)
    rw [show N^2=N^(2:ℝ) by norm_num,←Real.rpow_add op]
    exact Real.one_le_rpow np (by linarith)
  have zr : z.re ≤ -2 := by dsimp [z];simp;linarith
  have nk:=multiplier_bound z zr
  have pf : 0<‖(norm K J:ℂ)^(-s)*factor z‖ := norm_pos_iff.2 (den_ne J (by linarith))
  have den : 1≤(36*N^2*(1+‖s‖)^2)*‖(norm K J:ℂ)^(-s)*factor z‖ := by
    have u:=one_le_mul_of_one_le_of_one_le nfac nk
    have zn : ‖z‖=3*‖s‖ := by dsimp [z];rw [norm_mul,norm_neg];norm_num
    rw [zn] at u
    rw [norm_mul];apply u.trans
    have h : ‖s‖^2≤(1+‖s‖)^2 := by nlinarith [norm_nonneg s]
    have p:=mul_le_mul_of_nonneg_left h (show 0≤36*N^2*‖(norm K J:ℂ)^(-s)‖*‖factor z‖ by positivity)
    nlinarith only [p]
  let H:=mellin (remainder (count J (fun _ => 1)) M) z
  have hn : ‖(s-1)*H+M/3‖≤(B+‖M‖)*(1+‖s‖) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_div,Complex.norm_ofNat]
    have s1 : ‖s-1‖≤1+‖s‖ := by simpa [add_comm] using norm_sub_le s (1:ℂ)
    have m : ‖s-1‖*‖H‖≤(1+‖s‖)*B := mul_le_mul s1 (est s lo hi) (norm_nonneg H) (by positivity)
    nlinarith [norm_nonneg M,mul_nonneg (norm_nonneg M) (norm_nonneg s)]
  change ‖((s-1)*H+M/3)/((norm K J:ℂ)^(-s)*factor z)‖≤_
  rw [norm_div];apply (div_le_iff₀ pf).2
  apply hn.trans
  have b0 : 0≤(B+‖M‖)*(1+‖s‖) := by positivity
  calc
    _ ≤ ((B+‖M‖)*(1+‖s‖))*((36*N^2*(1+‖s‖)^2)*‖(norm K J:ℂ)^(-s)*factor z‖) :=
      le_mul_of_one_le_right b0 den
    _ = _ := by dsimp [A];ring

theorem polynomial (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ s : ℂ,3/4 ≤ s.re → s.re≤2 → ‖cleared deg s‖≤A*(1+‖s‖)^3 := by
  choose A pos bounds using class_bound deg
  refine ⟨max 1 (∑ c : ClassGroup (𝓞 K),A (anchor c)),le_max_left _ _,?_⟩
  intro s lo hi;unfold cleared
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ c : ClassGroup (𝓞 K), A (anchor c)*(1+‖s‖)^3 :=
      sum_le_sum (fun c _ => bounds _ s lo hi)
    _ = (∑ c : ClassGroup (𝓞 K),A (anchor c))*(1+‖s‖)^3 := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

#print axioms polynomial
end ThreeCubesResearch.HBMTranslatedHeckeDedekindGrowth
