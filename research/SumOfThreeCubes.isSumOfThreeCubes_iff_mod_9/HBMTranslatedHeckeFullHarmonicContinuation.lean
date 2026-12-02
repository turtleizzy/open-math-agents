import HBMTranslatedHeckePrimeHarmonicDetector
import HBMTranslatedHeckeGlobalHarmonicMellin
import HBMTranslatedHeckeMellinRegularity
import HBMTranslatedHeckeStripBounds

/-! Holomorphic continuation of every nonprincipal imprimitive Hecke Euler product
of a compatible cubic field harmonic, with a conductor-uniform strip bound. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullHarmonicContinuation
open NumberField NumberField.Units MeasureTheory Set Filter HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeWeight
  HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeGlobalRadialDilation HBMTranslatedHeckePositivity
  HBMTranslatedHeckeTentMellin HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeStripBounds
open scoped Classical nonZeroDivisors Topology Asymptotics
variable {K : Type*} [Field K] [NumberField K]

def continued (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (s : ℂ) :=
  mellin (all (amplitude Q ν)) (-3*s)/factor (-3*s)

theorem agrees (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (s : ℂ) (sp : 1<s.re) : continued Q ν s=productValue (imprimitive Q ν) s :=
  HBMTranslatedHeckeGlobalHarmonicMellin.euler deg Q ν s sp

theorem continuous (deg : Module.finrank ℚ K=3) (f : NZ K→ℂ) : ContinuousOn (all f) (Ioi 0) := by
  apply ContinuousOn.congr (f:=fun Y => ∑ c : ClassGroup (𝓞 K),HBMTranslatedHeckeRadialContinuity.count (anchor c) f (HBMTranslatedHeckeIdealSublattice.scale (anchor c)*Y))
  · apply continuousOn_finsetSum;intro c _
    apply (HBMTranslatedHeckeRadialContinuity.continuous (anchor c) f).comp (continuousOn_const.mul continuousOn_id)
    intro Y yp;exact mul_pos (Real.exp_pos _) yp
  · intro Y yp;exact classes deg f yp

theorem at_zero (a : NZ K→ℂ) {Y : ℝ} (yp : 0<Y) (ys : Y≤Real.exp (-1)) :
    all a Y=0 := by
  apply (tsum_congr (g:=fun _ : NZ K => (0:ℂ)) ?_).trans tsum_zero
  intro I
  have j : (1:ℝ)≤norm K (1:NZ K) := by exact_mod_cast positive (1:NZ K)
  have i : (1:ℝ)≤norm K I := by exact_mod_cast positive I
  have l := Real.log_nonneg (one_le_mul_of_one_le_of_one_le j i)
  have r := Real.log_le_log yp ys
  rw [Real.log_exp] at r
  have eq : window Y I=0 := by
    change max 0 (1-|_|)=0
    apply max_eq_left
    have nn := mul_nonneg l (inv_nonneg.2 (Nat.cast_nonneg (Module.finrank ℚ K)))
    linarith [le_abs_self (Real.log ((norm K (1:NZ K):ℝ)*norm K I)*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y)]
  simp [eq]

theorem upper (a : NZ K→ℂ) {C Y₀ : ℝ} (h : ∀ Y,Y₀≤Y → ‖all a Y‖≤C*Y^2) :
    (all a)=O[atTop] (fun Y : ℝ => Y^(2:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop Y₀] with Y hy
  rw [show (2:ℝ)=((2:ℕ):ℝ) from rfl,Real.rpow_natCast,Real.norm_of_nonneg (sq_nonneg Y)]
  exact h Y hy

theorem lower (a : NZ K→ℂ) (b : ℝ) :
    (all a)=O[𝓝[>] 0] (fun Y : ℝ => Y^b) := by
  apply Asymptotics.IsBigO.of_bound 0
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Real.exp_pos (-1)))] with Y yp ys
  rw [at_zero a yp ys.le,norm_zero,zero_mul]

theorem regular (deg : Module.finrank ℚ K=3) (a : NZ K→ℂ) {C Y₀ : ℝ} (h : ∀ Y,Y₀≤Y → ‖all a Y‖≤C*Y^2)
    {z : ℂ} (hz : z.re < -2) : DifferentiableAt ℂ (mellin (all a)) z := by
  have l : LocallyIntegrableOn (all a) (Ioi 0) := (continuous deg a).locallyIntegrableOn measurableSet_Ioi
  apply mellin_differentiableAt_of_isBigO_rpow (a:= -2) (b:=z.re-1) l _ hz (lower a _) (by linarith)
  simpa using upper a h

theorem cubic (deg : Module.finrank ℚ K=3) (a : NZ K→ℂ) {C Y₀ : ℝ} (h : ∀ Y,Y₀≤Y → ‖all a Y‖≤C*Y^2)
    {s : ℂ} (hs : 2/3<s.re) : DifferentiableAt ℂ (fun t => mellin (all a) (-3*t)) s := by
  have hz : (-3*s).re < -2 := by simp [Complex.neg_re,Complex.mul_re];linarith
  exact (regular deg a h hz).comp s (by fun_prop)

theorem mellin_bound (a : NZ K→ℂ) {B : ℝ} (bp : 0≤B)
    (h : ∀ Y : ℝ,0<Y → ‖all a Y‖≤B*Y^2) (s : ℂ) (lo : 3/4 ≤ s.re) (hi : s.re≤2) :
    ‖mellin (all a) (-3*s)‖≤B*(4*Real.exp 4) := by
  let p := -3*s.re+1
  let k := Real.exp (-1)
  have kp : 0<k := Real.exp_pos _
  have pp : p < -1 := by dsimp [p];linarith
  let f (Y : ℝ) := (Y:ℂ)^(-3*s-1)*all a Y
  have trim : (∫ Y in Ioi (0:ℝ),f Y)=(∫ Y in Ioi k,f Y) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi kp.le) (by
      intro Y y
      have z := at_zero a (show 0<Y from y.1) (le_of_not_gt (show ¬k<Y from y.2))
      simp [f,z])
  change ‖∫ Y in Ioi (0:ℝ),f Y‖≤_
  rw [trim]
  have ig : IntegrableOn (fun Y : ℝ => B*Y^p) (Ioi k) :=
    (integrableOn_Ioi_rpow_of_lt pp kp).const_mul B
  have est : ‖∫ Y in Ioi k,f Y‖≤∫ Y in Ioi k,B*Y^p := by
    apply norm_integral_le_of_norm_le ig
    apply (ae_restrict_iff' measurableSet_Ioi).2
    filter_upwards with Y y
    have yp := kp.trans (show k<Y from y)
    change ‖(Y:ℂ)^(-3*s-1)*all a Y‖≤_
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos yp,Complex.sub_re,Complex.one_re]
    have ex : (-3*s).re= -3*s.re := by simp
    rw [ex]
    calc
      _ ≤ Y^(-3*s.re-1)*(B*Y^2) := mul_le_mul_of_nonneg_left (h Y yp) (Real.rpow_nonneg yp.le _)
      _ = _ := by
        rw [show Y^2=Y^(2:ℝ) by norm_num,←mul_left_comm B,←Real.rpow_add yp]
        congr 2;dsimp [p];ring
  apply est.trans
  rw [integral_const_mul,integral_Ioi_rpow_of_lt pp kp]
  apply mul_le_mul_of_nonneg_left _ bp
  rw [show -(k^(p+1))/(p+1)=k^(p+1)/(-(p+1)) by rw [div_neg,neg_div],show k=Real.exp (-1) from rfl,←Real.exp_mul]
  apply (div_le_iff₀ (by linarith : 0 < -(p+1))).2
  have ex : Real.exp (-1*(p+1))≤Real.exp 4 := Real.exp_le_exp.2 (by dsimp [p];linarith)
  have gap : 1/4≤ -(p+1) := by dsimp [p];linarith
  nlinarith [Real.exp_pos 4, mul_nonneg (Real.exp_pos 4).le (sub_nonneg.2 gap)]

theorem holomorphic (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
    (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (r : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
    (nontrivial : imprimitive (modulus (K:=K) q).val ν≠imprimitive (modulus (K:=K) q).val 1)
    (s : ℂ) (sp : 2/3<s.re) : DifferentiableAt ℂ (continued (modulus q).val ν) s := by
  obtain ⟨C,_,bound⟩:=HBMTranslatedHeckeGlobalHarmonicSaving.uniform deg
  have ex:=HBMTranslatedHeckePrimeHarmonicDetector.detect q ν nontrivial
  have bd:=bound q ql χ t ν r ex
  apply (cubic deg _ (Y₀:=1) (fun Y y1 => bd Y (zero_lt_one.trans_le y1)) sp).div
  · have sn : (-3*s)^2≠0 := pow_ne_zero _ (mul_ne_zero (by norm_num) (by intro h;rw [h,Complex.zero_re] at sp;linarith))
    unfold factor;fun_prop (disch := exact sn)
  · apply HBMTranslatedHeckeTentMellin.nonzero;simp;linarith

theorem polynomial (deg : Module.finrank ℚ K=3) :
    ∃ B : ℝ,1≤B ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (_ : imprimitive (modulus (K:=K) q).val ν≠imprimitive (modulus (K:=K) q).val 1)
      (s : ℂ),3/4 ≤ s.re → s.re≤2 → ‖continued (modulus q).val ν s‖≤B*q*(1+‖t‖)*‖s‖^2 := by
  obtain ⟨C,cp,bound⟩:=HBMTranslatedHeckeGlobalHarmonicSaving.uniform deg
  let B:=C*(144*Real.exp 4)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro q inst ql χ t ν r n s lo hi
  let b:=C*q*(1+‖t‖)
  have bp : 0≤b := by dsimp [b];positivity
  have h:=bound q ql χ t ν r (HBMTranslatedHeckePrimeHarmonicDetector.detect q ν n)
  have mm:=mellin_bound _ bp h s lo hi
  let z:=-3*s
  have zr : z.re≤ -2 := by dsimp [z];simp;linarith
  have nf : factor z≠0 := HBMTranslatedHeckeTentMellin.nonzero (by linarith)
  have nk:=multiplier_bound z zr
  have zn : ‖z‖=3*‖s‖ := by dsimp [z];rw [norm_mul,norm_neg];norm_num
  rw [zn] at nk
  change ‖mellin (all (amplitude (modulus q).val ν)) z/factor z‖≤_
  rw [norm_div];apply (div_le_iff₀ (norm_pos_iff.2 nf)).2
  apply mm.trans
  have m:=mul_le_mul_of_nonneg_left nk (show 0≤b*(4*Real.exp 4) by positivity)
  rw [mul_one] at m
  calc
    _ ≤ _ := m
    _ = B*q*(1+‖t‖)*‖s‖^2*‖factor z‖ := by dsimp only [b,B];ring
    _ ≤ _ := by gcongr;exact le_max_right _ _

#print axioms polynomial
#print axioms agrees
#print axioms holomorphic
end ThreeCubesResearch.HBMTranslatedHeckeFullHarmonicContinuation
