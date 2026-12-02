import HBMTranslatedHeckeEulerCenter
import Mathlib.Analysis.Complex.JensenFormula

/-! A conductor- and height-uniform logarithmic upper bound for zeros of
a genuine Hecke L-function, counted with analytic multiplicity, in disks
of radius 3/8 centered at 5/4+iy. This is a local zero count, not yet the
logarithmic zero-free region. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeJensenCount
open NumberField NumberField.Units Complex Set Metric MeromorphicOn
  HBMTranslatedHeckeEulerCenter HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift
  HBMTranslatedHeckeStripGrowth HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSmoothIdealSaving
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem strip (y : ℝ) (z : ℂ) (hz : z∈closedBall (center y) (1/2)) :
    3/4 ≤ z.re ∧ z.re≤2 ∧ ‖z‖≤2+|y| := by
  have d : ‖z-center y‖≤1/2 := by simpa only [mem_closedBall,dist_eq_norm] using hz
  have re : (center y).re=5/4 := by norm_num [HBMTranslatedHeckeEulerCenter.center]
  have ab := (Complex.abs_re_le_norm (z-center y)).trans d
  rw [Complex.sub_re,re,abs_le] at ab
  have c : ‖center y‖≤5/4+|y| := by
    apply (norm_add_le _ _).trans
    norm_num [norm_div,norm_mul,Real.norm_eq_abs]
  have nz : ‖z‖≤‖z-center y‖+‖center y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z-center y) (center y)
  exact ⟨by linarith [ab.1],by linarith [ab.2],by linarith⟩

theorem zeros (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : ∀ i,0≤t i ∧ t i<1) (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (y : ℝ), (∑ᶠ u,divisor (global (modulus (K:=K) q).val ν) (closedBall (center y) (3/8)) u : ℤ) ≤
        Real.log (A*q*(2+|y|)^2)/Real.log (4/3) := by
  obtain ⟨B,bp,b⟩ := uniform deg
  have zp : 1≤zetaCap K := le_max_left _ _
  refine ⟨B*zetaCap K,one_le_mul_of_one_le_of_one_le bp zp,?_⟩
  intro q inst ql χ nc t ν ht r y
  let f := global (modulus (K:=K) q).val ν
  let M : ℝ := B*q*(2+|y|)^2
  have hm : 1≤M := by
    apply one_le_mul_of_one_le_of_one_le
    · exact one_le_mul_of_one_le_of_one_le bp (by exact_mod_cast ql.le)
    · nlinarith [abs_nonneg y,sq_nonneg |y|]
  have op : IsOpen {w : ℂ | 2/3<w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ f {w : ℂ | 2/3<w.re} :=
    fun z hz => (holomorphic deg q ql χ nc t ν r z hz).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ f (closedBall (center y) |(1/2:ℝ)|) := by
    apply (hd.analyticOnNhd op).mono
    intro z hz
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at hz
    change 2/3<z.re
    linarith [(strip y z hz).1]
  have lb := lower deg (modulus (K:=K) q).val ν y
  have pos : 0<‖f (center y)‖ := (inv_pos.2 (zero_lt_one.trans_le zp)).trans_le lb
  have hb (z : ℂ) (hz : z∈sphere (center y) |(1/2:ℝ)|) : ‖f z‖≤M := by
    have cz := sphere_subset_closedBall hz
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)] at cz
    obtain ⟨lo,hi,sz⟩ := strip y z cz
    apply (b q ql χ nc t ν ht r z lo hi).trans
    dsimp only [M];gcongr
  have h := AnalyticOnNhd.sum_divisor_le (r:=(3/8:ℝ)) (R:=(1/2:ℝ)) (by norm_num) (by norm_num)
    hm ha (norm_pos_iff.1 pos) hb
  rw [abs_of_pos (by norm_num : (0:ℝ)<3/8),show (1/2:ℝ)/(3/8)=4/3 by norm_num] at h
  apply h.trans
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (div_pos (zero_lt_one.trans_le hm) pos)
  apply (div_le_iff₀ pos).2
  have zpos := zero_lt_one.trans_le zp
  have prod : 1≤zetaCap K*‖f (center y)‖ := by
    rw [←one_div,div_le_iff₀ zpos,mul_comm] at lb;exact lb
  calc
    M ≤ M*(zetaCap K*‖f (center y)‖) := le_mul_of_one_le_right (zero_le_one.trans hm) prod
    _ = _ := by dsimp [M];ring

#print axioms zeros
end ThreeCubesResearch.HBMTranslatedHeckeJensenCount
