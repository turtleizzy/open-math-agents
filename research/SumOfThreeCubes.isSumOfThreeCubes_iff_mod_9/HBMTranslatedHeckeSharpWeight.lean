import HBMTranslatedHeckeRampMellin

/-! A uniform Mellin weight constant below one and supported below
one plus a prescribed positive width. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSharpWeight
open Complex MeasureTheory Set HBMTranslatedHeckeRampMellin HBMTranslatedHeckePerronTest
  HBMTranslatedHeckeTentInversion
open scoped Classical

def shape (b x : ℝ) := ramp (1+b) x-ramp 1 x
def factor (b : ℝ) (s : ℂ) := (((1+b:ℝ):ℂ)^(s+1)-1)/(s*(s+1))

theorem transform {b : ℝ} (bp : 0<b) (s : ℂ) (sp : 0<s.re) :
    MellinConvergent (shape b) s ∧ mellin (shape b) s=factor b s := by
  obtain ⟨ca,ma⟩ := HBMTranslatedHeckeRampMellin.integral (1+b) (by linarith) s sp
  obtain ⟨cb,mb⟩ := HBMTranslatedHeckeRampMellin.integral 1 (by norm_num) s sp
  have eq (x : ℝ) : (x:ℂ)^(s-1) • shape b x =
      (x:ℂ)^(s-1) • ramp (1+b) x-(x:ℂ)^(s-1) • ramp 1 x := smul_sub _ _ _
  constructor
  · unfold MellinConvergent;simp only [eq];exact ca.sub cb
  · unfold mellin;simp only [eq]
    rw [MeasureTheory.integral_sub ca cb]
    change mellin (ramp (1+b)) s-mellin (ramp 1) s=_
    rw [ma,mb,Complex.ofReal_one,Complex.one_cpow,←sub_div];rfl

theorem bound {b : ℝ} (b0 : 0≤b) (b1 : b≤1) (s : ℂ) (lo : 1/2 ≤ s.re) (hi : s.re≤2) :
    ‖factor b s‖≤cap/(1+s.im^2) := by
  have ap : 0<1+b := by linarith
  have a1 : 1≤1+b := by linarith
  have ah : 1+b≤2 := by linarith
  have val : ‖((1+b:ℝ):ℂ)^(s+1)‖≤8 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ap];simp only [Complex.add_re,Complex.one_re]
    calc
      _ ≤ (1+b)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le a1 (by linarith)
      _ = (1+b)^3 := Real.rpow_natCast _ _
      _ ≤ (2:ℝ)^3 := pow_le_pow_left₀ ap.le ah _
      _ = 8 := by norm_num
  have caplo : 9≤2*Real.exp 2+2 := by
    have e : 2≤Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add];nlinarith [mul_nonneg (sub_nonneg.2 e) (show 0≤Real.exp 1+2 by positivity)]
  have num : ‖((1+b:ℝ):ℂ)^(s+1)-1‖≤2*Real.exp 2+2 := by
    have h := norm_sub_le (((1+b:ℝ):ℂ)^(s+1)) (1:ℂ);rw [norm_one] at h;linarith
  have den : (1+s.im^2)/4≤‖s‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [sq_nonneg s.im,mul_nonneg (sub_nonneg.2 lo) (show 0 ≤ s.re+1/2 by linarith)]
  have norm_le : ‖s‖≤‖s+1‖ := by
    have h : ‖s‖^2≤‖s+1‖^2 := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
      simp only [Complex.add_im,Complex.add_re,Complex.one_im,Complex.one_re,add_zero];nlinarith
    nlinarith [norm_nonneg s,norm_nonneg (s+1)]
  have de : (1+s.im^2)/4≤‖s‖*‖s+1‖ := den.trans (by rw [pow_two];exact mul_le_mul_of_nonneg_left norm_le (norm_nonneg _))
  rw [factor,norm_div,norm_mul]
  calc
    _ ≤ (2*Real.exp 2+2)/((1+s.im^2)/4) := div_le_div₀ (by positivity) num (by positivity) de
    _ = _ := by unfold cap;field_simp [show 1+s.im^2≠0 by positivity]<;>ring

def test (b : ℝ) (bp : 0<b) (b1 : b≤1) : Test where
  weight := shape b
  multiplier := factor b
  continuous_pos _ _ := by unfold shape ramp;fun_prop
  converges s sp := (transform bp s sp).1
  exact_mellin s sp := (transform bp s sp).2
  regular s sp := by
    have ap : 0<1+b := by linarith
    have sn : s≠0 := by intro h;rw [h,Complex.zero_re] at sp;linarith
    have pn : s+1≠0 := by intro h;have z:=congrArg Complex.re h;simp at z;linarith
    unfold factor
    exact ((((differentiableAt_id.add_const (1:ℂ)).const_cpow (.inl (Complex.ofReal_ne_zero.2 ap.ne'))).sub_const 1).div
      (differentiableAt_id.mul (differentiableAt_id.add_const 1)) (mul_ne_zero sn pn))
  decay s := bound bp.le b1 s

theorem flat {b x : ℝ} (bp : 0≤b) (hx : x≤1) : shape b x=(b:ℂ) := by
  unfold shape ramp;rw [max_eq_right (by linarith : 0≤1+b-x),max_eq_right (by linarith : 0≤1-x)]
  push_cast;ring

theorem off {b x : ℝ} (bp : 0≤b) (hx : 1+b≤x) : shape b x=0 := by
  unfold shape ramp;rw [max_eq_left (by linarith : 1+b-x≤0),max_eq_left (by linarith : 1-x≤0)]
  simp

theorem norm_le {b x : ℝ} (bp : 0≤b) : ‖shape b x‖≤b := by
  by_cases h : x≤1
  · rw [flat bp h,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg bp]
  by_cases k : 1+b≤x
  · rw [off bp k,norm_zero];exact bp
  unfold shape ramp
  rw [max_eq_right (by linarith : 0≤1+b-x),max_eq_left (by linarith : 1-x≤0)]
  simp only [Complex.ofReal_zero,sub_zero,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (by linarith)];linarith

#print axioms test
#print axioms flat
#print axioms off
#print axioms norm_le
end ThreeCubesResearch.HBMTranslatedHeckeSharpWeight
