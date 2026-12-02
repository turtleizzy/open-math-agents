import HBMTranslatedHeckeFullPerronTest
import HBMTranslatedHeckeFullPerronStrip
import HBMTranslatedHeckePerronTest
import HBMTranslatedHeckePerronRectangle

/-! An explicit, uniform three-term bound for every normalized Mellin weight over
prime-ideal powers obtained by shifting the contour. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullPerronTestEstimate
open HBMTranslatedHeckeFullHarmonicContinuation NumberField NumberField.Units Complex Set Filter MeasureTheory HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePolynomialWidth
  HBMTranslatedHeckePositivity HBMTranslatedHeckePerronTest HBMTranslatedHeckeTentInversion
  HBMTranslatedHeckeSmoothedPerron HBMTranslatedHeckePerronTail
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem estimate (deg : Module.finrank ℚ K=3) :
    ∃ k C D ε : ℝ,0<k ∧ k≤1/64 ∧ 0<C ∧ 0<D ∧ 0<ε ∧
    ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (_ : imprimitive (modulus (K:=K) q).val (ν^2)≠imprimitive (modulus (K:=K) q).val 1)
      (test : Test) (T δ X : ℝ),0<T → 0<δ → δ<ε → δ≤1/32 → 1≤X →
      let W:=1+Real.log (parameter q t T)
      let h:=k/W
      ‖primeSum test (imprimitive (modulus (K:=K) q).val ν) X‖≤
        C*W^2*X^(1-h)*cap*mass +
        2*(C*W^2*X^(1+δ)*cap*weight T)*(δ+h) + 2*(D/δ^2*X^(1+δ)*cap)/T := by
  obtain ⟨k,C,kp,ks,cp,strip⟩ := HBMTranslatedHeckeFullPerronStrip.strip deg
  obtain ⟨D,ε,dp,ep,right⟩ := HBMTranslatedHeckeRightVertical.right K
  refine ⟨k,C,D,ε,kp,ks,cp,dp,ep,?_⟩
  intro q inst ql χ t ν r nq test T δ X tp dpos ds db x1 W h
  let Q:=(modulus (K:=K) q).val
  let L:=continued Q ν
  let H:=HBMTranslatedHeckePerronTest.integral test L X
  let a:=1-h
  let b:=1+δ
  have xp : 0<X := zero_lt_one.trans_le x1
  have nc:=HBMTranslatedHeckeFullLogWidth.first_nontrivial (modulus (K:=K) q).val ν nq
  have w1 : 1≤W := by dsimp [W];linarith [Real.log_nonneg (parameter_pos ql t T)]
  have hp : 0<h := div_pos kp (zero_lt_one.trans_le w1)
  have hs : h≤1/64 := (div_le_self kp.le w1).trans ks
  have al : 1/2≤a := by dsimp [a];linarith
  have ab : a≤b := by dsimp [a,b];linarith
  have b1 : 1<b := by dsimp [b];linarith
  have b2 : b≤2 := by dsimp [b];linarith
  have cap0 : 0≤cap := by unfold cap;positivity
  have info (z : ℂ) (ii : |z.im|≤T) (rl : a≤z.re) (rh : z.re≤b) :=
    strip q ql χ t ν r nq T tp.le z ii rl (rh.trans (by dsimp [b];linarith))
  have hd (z : ℂ) (rl : a≤z.re) (rh : z.re≤b) (il : -T≤z.im) (ih : z.im≤T) :
      DifferentiableAt ℂ H z := by
    obtain ⟨an,nz,_⟩ := info z (abs_le.2 ⟨il,ih⟩) rl rh
    apply HBMTranslatedHeckePerronTest.differentiable test xp an nz
    linarith
  have rectangle_bound (x y : ℝ) (xx : x∈Icc a b) (yy : |y|≤T) :
      ‖H ((x:ℂ)+y*I)‖≤C*W^2*X^x*cap*weight y := by
    let z:ℂ:=(x:ℂ)+y*I
    have re : z.re=x := by simp [z]
    have im : z.im=y := by simp [z]
    have h0 := (info z (im ▸ yy) (re ▸ xx.1) (re ▸ xx.2)).2.2
    simpa only [re,im] using HBMTranslatedHeckePerronTest.norm_bound test L xp
      (re ▸ al.trans xx.1) (re ▸ xx.2.trans b2) h0
  have top (x y : ℝ) (xx : x∈Icc a b) (hy : |y|=T) :
      ‖H ((x:ℂ)+y*I)‖≤C*W^2*X^b*cap*weight T := by
    apply (rectangle_bound x y xx hy.le).trans
    rw [show weight y=weight T by unfold weight;rw [←hy,sq_abs]]
    apply mul_le_mul_of_nonneg_right _ (by unfold weight;positivity)
    apply mul_le_mul_of_nonneg_right _ cap0
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le x1 xx.2) (by positivity)
  have rv (y : ℝ) : ‖H ((b:ℂ)+y*I)‖≤(D/δ^2*X^b*cap)*weight y := by
    let z:ℂ:=(b:ℂ)+y*I
    have re : z.re=b := by simp [z]
    have im : z.im=y := by simp [z]
    have d:=right (imprimitive Q ν) (omitted_norm Q ν) δ dpos ds z (re ▸ le_rfl)
    rw [←HBMTranslatedHeckeFullPerronTest.derivative deg Q ν (re ▸ b1)] at d
    simpa only [re,im] using HBMTranslatedHeckePerronTest.norm_bound test L xp (re ▸ al.trans ab) (re ▸ b2) d
  have rc : Continuous (fun y : ℝ => H ((b:ℂ)+y*I)) := by
    apply continuous_iff_continuousAt.2;intro y
    let z:ℂ:=(b:ℂ)+y*I
    have re : z.re=b := by simp [z]
    have hol : DifferentiableOn ℂ L {w : ℂ | 2/3<w.re} := fun w hw =>
      (HBMTranslatedHeckeFullHarmonicContinuation.holomorphic deg q ql χ t ν r nc w hw).differentiableWithinAt
    have az := hol.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) z (by change 2/3<z.re;rw [re];linarith)
    have nz : L z≠0 := by
      dsimp only [L];rw [HBMTranslatedHeckeFullHarmonicContinuation.agrees deg _ _ _ (re ▸ b1)]
      exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q ν) (re ▸ b1)).2
    have hc : ContinuousAt H z := (HBMTranslatedHeckePerronTest.differentiable test xp az nz (by rw [re];linarith)).continuousAt
    exact hc.comp (f:=fun v : ℝ => (b:ℂ)+v*I) (x:=y) (show ContinuousAt (fun v : ℝ => (b:ℂ)+v*I) y by fun_prop)
  have ri : Integrable (fun y : ℝ => H ((b:ℂ)+y*I)) :=
    (weight_integrable.const_mul (D/δ^2*X^b*cap)).mono' rc.aestronglyMeasurable (Eventually.of_forall rv)
  have fin := HBMTranslatedHeckePerronRectangle.shift H ab tp
    (show 0≤C*W^2*X^a*cap by positivity)
    (show 0≤D/δ^2*X^b*cap by positivity) hd (fun x hx => top x T hx (abs_of_pos tp))
    (fun x hx => top x (-T) hx (by simp [abs_of_pos tp]))
    (fun y hy => rectangle_bound a y ⟨le_rfl,ab⟩ (abs_le.2 hy)) rv ri
  have diff : b-a=δ+h := by dsimp [a,b];ring
  rw [diff] at fin
  rw [HBMTranslatedHeckeFullPerronTest.perron test deg Q ν xp b1 b2,norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) _).trans fin
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤1/(2*Real.pi))]
  exact (div_le_one (by positivity)).2 (by linarith [Real.pi_gt_three])

#print axioms estimate
end ThreeCubesResearch.HBMTranslatedHeckeFullPerronTestEstimate
