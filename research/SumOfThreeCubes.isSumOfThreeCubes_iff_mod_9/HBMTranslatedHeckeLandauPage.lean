import HBMTranslatedHeckeQuadraticEuler
import HBMTranslatedHeckeMultiplyLift
import HBMTranslatedHeckePageConstants
import HBMTranslatedHeckeLogWidth

/-! At a common modulus, two real Hecke characters with nonprincipal
finite parts and nonprincipal product cannot both have exceptional real
zeros in a logarithmic interval to the left of one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauPage
open NumberField NumberField.Units Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckePolynomialWidth HBMTranslatedHeckeLandauHorizontal
  HBMTranslatedHeckeLandauLift HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeQuadraticEuler
  HBMTranslatedHeckePrincipalComparison
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def scale (q : ℕ) (t w : Fin (rank K)→ℝ) := (q:ℝ)*(1+‖t‖+‖w‖)*4

theorem no_pair (deg : Module.finrank ℚ K=3) :
    ∃ c : ℝ,0<c ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ ψ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1) (_ : ψ≠1) (_ : χ*ψ≠1)
      (t w : Fin (rank K)→ℝ) (u v : Char K) (_ : u^2=1) (_ : v^2=1)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t u)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) ψ w v)
      (β γ : ℝ),1-c/(1+Real.log (scale q t w))≤β → 1-c/(1+Real.log (scale q t w))≤γ →
      global (modulus (K:=K) q).val u (β:ℂ)≠0 ∨ global (modulus (K:=K) q).val v (γ:ℂ)≠0 := by
  obtain ⟨A,a1,eval⟩ := HBMTranslatedHeckeLandauLift.compare deg
  obtain ⟨ε,ep,pp⟩ := pole_strip K
  obtain ⟨k,kp,ck⟩ := HBMTranslatedHeckeLogWidthConstants.constants A ε a1 ep
  refine ⟨k/16,by positivity,?_⟩
  intro q inst ql χ ψ cn pn both t w u v u2 v2 ru rv β γ b0 g0
  let Q:=(modulus (K:=K) q).val
  have nonzero (n : Char K) (x : ℝ) (xp : 1<x) : global Q n (x:ℂ)≠0 := by
    rw [euler deg Q n (x:ℂ) xp]
    exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q n) xp).2
  by_cases bu : 1<β
  · exact Or.inl (nonzero u β bu)
  by_cases gu : 1<γ
  · exact Or.inr (nonzero v γ gu)
  by_contra! hz
  obtain ⟨uz,vz⟩ := hz
  let P:=scale q t w
  let η:=k/(1+Real.log P)
  let D:=error (Real.log (8*A*P))
  let E:=D*(3*η)
  have ap:=zero_lt_one.trans_le a1
  have q1 : 1≤(q:ℝ) := by exact_mod_cast ql.le
  have P1 : 1≤P := by
    dsimp [P,scale]
    nlinarith [norm_nonneg t,norm_nonneg w,
      mul_nonneg (show 0≤(q:ℝ) by positivity) (norm_nonneg t),mul_nonneg (show 0≤(q:ℝ) by positivity) (norm_nonneg w)]
  obtain ⟨yp,ys,ye,ee⟩ := ck P P1
  change 0<η at yp
  change η≤1/32 at ys
  change 4*η<ε at ye
  change Real.exp (15*η*D)≤4/3 at ee
  have up : 1<1+η := by linarith
  have vp : 1<1+4*η := by linarith
  have log0 : 0≤Real.log (8*A*P) := Real.log_nonneg (by nlinarith [one_le_mul_of_one_le_of_one_le a1 P1])
  have D0 : 0≤D := by
    dsimp [D,error]
    have l:=Real.log_pos (by norm_num : (1:ℝ)<4/3)
    have z:=Real.log_pos (by norm_num : (1:ℝ)<8)
    positivity
  have E0 : 0≤E := by dsimp [E];positivity
  have hE : Real.exp (5*E)≤4/3 := by convert ee using 2;dsimp [E];ring
  have small (h : Fin (rank K)→ℝ) (small : ‖h‖≤‖t‖+‖w‖) :
      Real.exp (error (Real.log (A*parameter q h 0))*(3*η))≤Real.exp E := by
    apply Real.exp_le_exp.2;apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply log_error_mono;apply Real.log_le_log (mul_pos ap (zero_lt_one.trans_le (parameter_pos ql h 0)))
    have m : parameter q h 0≤P := by
      dsimp [P,scale,parameter];rw [abs_zero,add_zero];norm_num
      nlinarith [mul_le_mul_of_nonneg_left small (show 0≤(q:ℝ) by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left m ap.le,mul_pos ap (zero_lt_one.trans_le P1)]
  have hb : 1-η/16≤β := by convert b0 using 1;dsimp [η,P];ring
  have hg : 1-η/16≤γ := by convert g0 using 1;dsimp [η,P];ring
  have L := (eval q ql χ cn t u ru 0 η yp ys).2 β hb (le_of_not_gt bu) (by simpa using uz)
  have M := (eval q ql ψ pn w v rv 0 η yp ys).2 γ hg (le_of_not_gt gu) (by simpa using vz)
  have T := (eval q ql (χ*ψ) both (t+w) (u*v) (HBMTranslatedHeckeMultiplyLift.multiply _ ru rv) 0 η yp ys).1
  have principal_bound : principal Q (1+η)≤5*principal Q (1+4*η) := by
    have e:=pp Q (1+η) (1+4*η) up (by linarith) (by linarith)
    rw [add_sub_cancel_left,add_sub_cancel_left,show 4*η/η=4 by field_simp] at e
    norm_num at e
    exact (div_le_iff₀ (positive Q vp)).1 e
  have val (n : Char K) (x : ℝ) : size Q n x 0=‖productValue (imprimitive Q n) x‖ := by simp [size]
  have pos (n : Char K) : 0<size Q n (1+4*η) 0 := by
    rw [val,norm_pos_iff];exact (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q n) vp).2
  have l := small t (by linarith [norm_nonneg w])
  have m := small w (by linarith [norm_nonneg t])
  have z := small (t+w) (norm_add_le _ _)
  apply HBMTranslatedHeckePageConstants.impossible (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (positive Q vp) (pos u) (pos v) (pos (u*v)) E0 principal_bound
    (L.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (norm_nonneg _)) (by norm_num)))
    (M.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (norm_nonneg _)) (by norm_num)))
    (T.trans (mul_le_mul_of_nonneg_left z (norm_nonneg _))) hE
  simpa [size,principal,quartet,Q] using
    (HBMTranslatedHeckeQuadraticEuler.comparison Q u v u2 v2 up (show 1+η≤1+4*η by linarith))

#print axioms no_pair
end ThreeCubesResearch.HBMTranslatedHeckeLandauPage
