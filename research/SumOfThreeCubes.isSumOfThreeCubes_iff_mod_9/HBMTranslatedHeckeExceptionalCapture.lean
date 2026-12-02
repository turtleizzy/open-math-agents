import HBMTranslatedHeckeSingleExceptional
import HBMTranslatedHeckeRealHigh

/-! Every zero of a real nonprincipal character inside a uniform
logarithmic strip is captured by one small disk of total multiplicity
at most one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeExceptionalCapture
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeContourDisk HBMTranslatedHeckeNearFactors HBMTranslatedHeckeRealHigh
  HBMTranslatedHeckeQuadraticEuler HBMTranslatedHeckePolynomialWidth
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def distanceFromOne (β y : ℝ) := ‖((β:ℂ)+I*y)-1‖

theorem capture (deg : Module.finrank ℚ K=3) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : Char K) (_ : ν^2=1)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),
      let Q:=(modulus (K:=K) q).val
      let f:=translated Q ν 0
      ∃ η : ℝ,0<η ∧ nearCount f η≤1 ∧
        ∀ β y : ℝ,1-c/(1+Real.log (conductor (K:=K) q t y))≤β → global Q ν ((β:ℂ)+I*y)=0 →
          distanceFromOne β y≤η/16 ∧ distanceFromOne β y≤1/16 := by
  obtain ⟨k,kp,low⟩:=HBMTranslatedHeckeSingleExceptional.at_most_one deg
  let cap:=min (k/5000) (1/5000)
  have cp : 0<cap := lt_min (by positivity) (by norm_num)
  obtain ⟨d,dp,ds,high⟩:=small_real_character deg cp
  refine ⟨d/16,by positivity,?_⟩
  intro q inst ql χ cn t ν real r Q f
  let P₀:=parameter q t 0
  let L₀:=1+Real.log P₀
  have p0 : 1≤P₀ := parameter_pos ql t 0
  have l0 : 1≤L₀ := by dsimp only [L₀];linarith [Real.log_nonneg p0]
  have lp:=zero_lt_one.trans_le l0
  refine ⟨k/L₀,div_pos kp lp,low q ql χ cn t ν real r,?_⟩
  intro β y lb nz
  let P:=conductor (K:=K) q t y
  let L:=1+Real.log P
  have pp : P₀≤P := by
    apply le_trans _ (le_max_left _ _)
    dsimp [P₀,parameter];rw [abs_zero,add_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg y]) _
  have L0 : L₀≤L := by dsimp only [L,L₀];linarith [Real.log_le_log (zero_lt_one.trans_le p0) pp]
  have Lp:=lp.trans_le L0
  have ratio:=div_le_div_of_nonneg_left dp.le lp L0
  have δp:=div_pos dp Lp
  have br : β≤1 := by
    by_contra! large
    have hs : 1<((β:ℂ)+I*y).re := by simpa using large
    rw [euler deg Q ν _ hs] at nz;exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q ν) hs).2 nz
  have bl : 1-(d/L)/16≤β := by convert lb using 1;dsimp [L,P];ring
  have yy : |y|<300*(d/L) := by
    by_contra! h
    exact (high q ql χ cn t ν real r β y h bl) nz
  have sep : distanceFromOne β y≤301*(d/L₀) := by
    have eq : ((β:ℂ)+I*y)-1=((β-1:ℝ):ℂ)+I*y := by push_cast;ring
    have hn:=norm_add_le ((β-1:ℝ):ℂ) (I*y)
    rw [←eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith),norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs] at hn
    change ‖((β:ℂ)+I*y)-1‖≤_
    linarith
  have l := ds.trans (min_le_left (k/5000) (1/5000:ℝ))
  have sh := ds.trans (min_le_right (k/5000) (1/5000:ℝ))
  constructor
  · apply sep.trans;apply (div_le_div_iff_of_pos_right lp).2 (by linarith : 301*d≤k/16) |>.trans_eq' (by ring) |>.trans_eq (by ring)
  · apply sep.trans
    have hl:=(div_le_self dp.le l0).trans sh
    linarith

#print axioms capture
end ThreeCubesResearch.HBMTranslatedHeckeExceptionalCapture
