import HBMTranslatedHeckeLogWidth
import HBMTranslatedHeckeLandauExpansion

/-! Uniform Jensen data and horizontal separation of every disk zero
from the inner half of the logarithmic strip. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeContourDisk
open NumberField NumberField.Units Complex Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckePolynomialWidth HBMTranslatedHeckeLandauFactor
  HBMTranslatedHeckeLandauEstimate HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeEulerCenter
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def translated (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (y : ℝ) (w : ℂ) :=
  global Q ν (center y+w)

theorem data (deg : Module.finrank ℚ K=3) :
    ∃ A : ℝ,1≤A ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (y : ℝ),
      let f:=translated (modulus (K:=K) q).val ν y
      ∃ M : ℝ,1≤M ∧ AnalyticOnNhd ℂ f outer ∧ f 0≠0 ∧ (∀ w∈outer,‖f w‖≤M) ∧
        0<M/‖f 0‖ ∧ M/‖f 0‖≤A*parameter q t y := by
  obtain ⟨B,bp,unif⟩ := HBMTranslatedHeckeFrequencyGrowth.uniform deg
  have z1 : 1≤zetaCap K := le_max_left _ _
  have zp : 0<zetaCap K := zero_lt_one.trans_le z1
  refine ⟨B*zetaCap K,one_le_mul_of_one_le_of_one_le bp z1,?_⟩
  intro q inst ql χ nc t ν r y f
  let Q := (modulus (K:=K) q).val
  let P:=parameter q t y
  let M:=B*P
  have m1 : 1≤M := one_le_mul_of_one_le_of_one_le bp (parameter_pos ql t y)
  have hcenter (z : ℂ) (hz : z∈outer) : center y+z∈closedBall (center y) (1/2:ℝ) := by
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_left] using (mem_closedBall_zero_iff.1 hz)
  have st (z : ℂ) (hz : z∈outer) := HBMTranslatedHeckeJensenCount.strip y _ (hcenter z hz)
  have hd : DifferentiableOn ℂ (global Q ν) {w : ℂ | 2/3<w.re} := fun w hw =>
    (holomorphic deg q ql χ nc t ν r w hw).differentiableWithinAt
  have low : (zetaCap K)⁻¹≤‖f 0‖ := by simpa [f,translated] using lower deg Q ν y
  have fp : 0<‖f 0‖ := (inv_pos.2 zp).trans_le low
  refine ⟨M,m1,?_,norm_pos_iff.1 fp,?_,div_pos (zero_lt_one.trans_le m1) fp,?_⟩
  · intro z hz
    apply (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) _ (by
      change 2/3<(center y+z).re;linarith [(st z hz).1])).comp
    fun_prop
  · intro z hz
    obtain ⟨l,u,d⟩ := st z hz
    apply (unif q ql χ nc t ν r _ l u).trans
    calc
      _ ≤ B*q*(1+‖t‖)*(2+|y|)^2 := by gcongr
      _ = _ := by dsimp [M,P,parameter];ring
  · apply (div_le_iff₀ fp).2
    have prod : 1≤zetaCap K*‖f 0‖ := by rw [←one_div,div_le_iff₀ zp,mul_comm] at low;exact low
    calc
      M ≤ M*(zetaCap K*‖f 0‖) := le_mul_of_one_le_right (zero_le_one.trans m1) prod
      _ = _ := by dsimp [M,P];ring

theorem scale {c : ℝ} (cp : 0<c) : ∃ k : ℝ,0<k ∧ ∀ P : ℝ,1≤P →
    let h:=k/(1+Real.log P)
    0<h ∧ h≤1/64 ∧ 2*h≤c/(1+Real.log (4*P)) := by
  let k:=min (1/64) (c/(2*(1+Real.log 4)))
  have l4 : 0≤Real.log 4 := Real.log_nonneg (by norm_num)
  have kp : 0<k := lt_min (by norm_num) (by positivity)
  refine ⟨k,kp,?_⟩
  intro P p1
  have l0 := Real.log_nonneg p1
  have pp : 0<P := zero_lt_one.trans_le p1
  have hp : 0<1+Real.log P := by positivity
  have cap : k*(2*(1+Real.log 4))≤c := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨div_pos kp hp,(div_le_self kp.le (by linarith)).trans (min_le_left _ _),?_⟩
  rw [Real.log_mul (by norm_num : (4:ℝ)≠0) pp.ne']
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_div_assoc',div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).2
  calc
    _ ≤ (k*(2*(1+Real.log 4)))*(1+Real.log P) := by nlinarith [mul_nonneg (mul_nonneg kp.le l4) l0]
    _ ≤ _ := mul_le_mul_of_nonneg_right cap hp.le

theorem shift (q : ℕ) (t : Fin (rank K)→ℝ) (y : ℝ) {u : ℂ}
    (ui : u∈HBMTranslatedHeckeLandauFactor.inner) : parameter q t (y+u.im)≤4*parameter q t y := by
  have un : ‖u‖≤3/8 := mem_closedBall_zero_iff.1 ui
  have l := abs_add_le y u.im
  have im := Complex.abs_im_le_norm u
  calc
    _ ≤ (q:ℝ)*(1+‖t‖)*(2*(2+|y|))^2 := by unfold parameter;gcongr;linarith [abs_nonneg y]
    _ = _ := by unfold parameter;ring

#print axioms data
#print axioms scale
end ThreeCubesResearch.HBMTranslatedHeckeContourDisk
