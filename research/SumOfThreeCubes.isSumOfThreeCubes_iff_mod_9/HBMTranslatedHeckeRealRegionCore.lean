import HBMTranslatedHeckePrincipalPoleRatio
import HBMTranslatedHeckePoleRatioConstants
import HBMTranslatedHeckeLogWidth

/-! The shared zero-free argument for real characters away from the
short height interval affected by the principal pole. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRealRegionCore
open NumberField Complex HBMTranslatedIdealCounting HBMTranslatedHeckePositivity HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeLandauLift HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckePrincipalComparison
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def candidate (A P : ℝ) (Q : NZ K) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (f : ℂ→ℂ) (y : ℝ) :=
  ∀ (η β : ℝ),0<η → η≤1/32 → 300*η≤|y| → 1-η/16≤β → β≤1 → f ((β:ℂ)+I*y)=0 →
    size Q.val ν (1+η) y≤((101/100)*(17/64))*
      (size Q.val ν (1+4*η) y*Real.exp (error (Real.log (A*P))*(3*η)))

theorem small_region (deg : Module.finrank ℚ K=3) {A : ℝ} (a1 : 1≤A) {cap : ℝ} (capPos : 0<cap) :
    ∃ k : ℝ,0<k ∧ k≤cap ∧ ∀ (Q : NZ K) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (_ : ν^2=1)
      (f : ℂ→ℂ) (y P : ℝ) (_ : 1≤P) (_ : HBMTranslatedHeckePrincipalLandau.parameter Q (2*y)≤8*P)
      (_ : candidate A P Q ν f y) (β : ℝ),let η:=k/(1+Real.log P)
      300*η≤|y| → 1-η/16≤β → β≤1 → f ((β:ℂ)+I*y)≠0 := by
  obtain ⟨B,b1,pr⟩:=HBMTranslatedHeckePrincipalLandau.compare deg
  obtain ⟨ε,ep,pp⟩ := pole_strip K
  let ε' := min ε cap
  let C:=max A B
  have c1 : 1≤C := a1.trans (le_max_left _ _)
  obtain ⟨k,kp,ck⟩:=HBMTranslatedHeckeLogWidthConstants.constants C ε' c1 (lt_min ep capPos)
  have capK : k≤cap := by
    have test:=ck 1 le_rfl
    simp only [Real.log_one,add_zero,div_one] at test
    have h : 4*k < min ε cap := test.2.2.1
    linarith [min_le_right ε cap]
  refine ⟨k,kp,capK,?_⟩
  intro Q ν real f y P p1 p2 all β η high bl bh bz
  let D:=error (Real.log (8*C*P))
  let E:=D*(3*η)
  obtain ⟨yp,ys,ye,ee⟩ := ck P p1
  change 0<η at yp
  change η≤1/32 at ys
  change 4*η < min ε cap at ye
  have ye := ye.trans_le (min_le_left ε cap)
  change Real.exp (15*η*D)≤4/3 at ee
  have up : 1<1+η := by linarith
  have vp : 1<1+4*η := by linarith
  have x0:=zero_lt_one.trans_le p1
  have one (a x : ℝ) (ap : 0<a) (ac : a≤C) (xp : 0<x) (xc : x≤8*P) :
      Real.exp (error (Real.log (a*x))*(3*η))≤Real.exp E := by
    apply Real.exp_le_exp.2;apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply log_error_mono;apply Real.log_le_log (mul_pos ap xp)
    calc
      _ ≤ C*(8*P) := mul_le_mul ac xc xp.le (zero_le_one.trans c1)
      _ = _ := by ring
  have hU : principal Q.val (1+η)≤5*principal Q.val (1+4*η) := by
    have h:=pp Q.val (1+η) (1+4*η) up (by linarith) (by linarith)
    rw [add_sub_cancel_left,add_sub_cancel_left,show 4*η/η=4 by field_simp] at h
    norm_num at h
    exact (div_le_iff₀ (positive Q.val vp)).1 h
  have L:=all η β yp ys high bl bh bz
  have l:=one A P (zero_lt_one.trans_le a1) (le_max_left _ _) x0 (by linarith)
  have L' : size Q.val ν (1+η) y≤((101/100)*(17/64))*(size Q.val ν (1+4*η) y*Real.exp E) :=
    L.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l (norm_nonneg _)) (by norm_num))
  let G:=HBMTranslatedHeckePrincipalLandau.parameter Q (2*y)
  have Gp : 0<G := zero_lt_one.trans_le (HBMTranslatedHeckePrincipalLandau.parameter_pos _ _)
  have t:=one B G (zero_lt_one.trans_le b1) (le_max_right _ _) Gp p2
  have T := (pr Q (2*y) η yp ys).1
  let F:=Real.exp (error (Real.log (B*G))*(3*η))
  have cle : HBMTranslatedHeckePrincipalLandau.size deg Q (1+η) (2*y) ≤
      F*HBMTranslatedHeckePrincipalLandau.size deg Q (1+4*η) (2*y) := by simpa only [F,G,mul_comm] using T
  have high2 : 300*η≤|2*y| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith [abs_nonneg y]
  have raw:=HBMTranslatedHeckePrincipalPoleRatio.remove deg Q yp high2 (Real.exp_pos _).le cle
  have T' : size Q.val (ν^2) (1+η) (2*y)≤(101/100)*(size Q.val (ν^2) (1+4*η) (2*y)*Real.exp E) := by
    rw [real];apply raw.trans
    rw [mul_assoc,mul_comm F];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t (norm_nonneg _)) (by norm_num)
  have anti:=HBMTranslatedHeckeEulerTwoPoint.comparison Q.val ν up (show 1+η≤1+4*η by linarith) y
  rw [HBMTranslatedHeckeLogWidth.weighted_eq,HBMTranslatedHeckeLogWidth.weighted_eq] at anti
  apply HBMTranslatedHeckePoleRatioConstants.contradiction (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (positive Q.val vp) (HBMTranslatedHeckeLogWidth.size_pos Q.val ν vp y)
    (HBMTranslatedHeckeLogWidth.size_pos Q.val (ν^2) vp (2*y)) hU L' T' _ anti
  convert ee using 2;dsimp [E];ring

theorem region (deg : Module.finrank ℚ K=3) {A : ℝ} (a1 : 1≤A) :
    ∃ k : ℝ,0<k ∧ ∀ (Q : NZ K) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (_ : ν^2=1)
      (f : ℂ→ℂ) (y P : ℝ) (_ : 1≤P) (_ : HBMTranslatedHeckePrincipalLandau.parameter Q (2*y)≤8*P)
      (_ : candidate A P Q ν f y) (β : ℝ),let η:=k/(1+Real.log P)
      300*η≤|y| → 1-η/16≤β → β≤1 → f ((β:ℂ)+I*y)≠0 := by
  obtain ⟨k,kp,_,all⟩:=small_region deg a1 (cap:=1) zero_lt_one
  exact ⟨k,kp,all⟩

#print axioms region
end ThreeCubesResearch.HBMTranslatedHeckeRealRegionCore
