import HBMTranslatedHeckePerronTail
import HBMTranslatedHeckeTentInversion
import HBMTranslatedHeckePolynomialWidth

/-! Choice of height exp H and scale exp(H²), including the entire range of
combined finite modulus and archimedean frequency up to exp H. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePerronRateConstants
open NumberField NumberField.Units HBMTranslatedHeckePolynomialWidth
  HBMTranslatedHeckePerronTail HBMTranslatedHeckeTentInversion
variable {K : Type*} [Field K] [NumberField K]

theorem log_parameter (q : ℕ) (t : Fin (rank K)→ℝ) {H : ℝ} (h1 : 1≤H)
    (level : (q:ℝ)*(1+‖t‖)≤Real.exp H) (ql : 1<q) :
    1+Real.log (parameter q t (Real.exp H))≤12*H := by
  let T:=Real.exp H
  have tp : 0<T := Real.exp_pos _
  have t1 : 1≤T := Real.one_le_exp (zero_le_one.trans h1)
  have pp := zero_lt_one.trans_le (parameter_pos ql t T)
  have b : parameter q t T≤9*Real.exp (3*H) := by
    change (q:ℝ)*(1+‖t‖)*(2+|T|)^2≤_
    rw [abs_of_pos tp]
    calc
      _ ≤ T*(3*T)^2 := by gcongr;linarith
      _ = _ := by rw [show Real.exp (3*H)=T^3 by simpa [T] using Real.exp_nat_mul H 3];ring
  have l := Real.log_le_log pp b
  rw [Real.log_mul (by norm_num : (9:ℝ)≠0) (Real.exp_pos _).ne',Real.log_exp] at l
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]

theorem rate {C D k H W : ℝ} (cp : 0<C) (dp : 0<D) (kp : 0<k) (ks : k≤1/64)
    (h1 : 1≤H) (w1 : 1≤W) (wh : W≤12*H) :
    let X:=Real.exp (H^2)
    let T:=Real.exp H
    let h:=k/W
    let δ:=1/H^2
    C*W^2*X^(1-h)*cap*mass + 2*(C*W^2*X^(1+δ)*cap*weight T)*(δ+h) +
      2*(D/δ^2*X^(1+δ)*cap)/T ≤
      (144*C*cap*mass+576*C*Real.exp 1*cap+2*D*Real.exp 1*cap)*
        H^4*X*Real.exp (-(k/12)*H) := by
  intro X T h δ
  have hp : 0<H := zero_lt_one.trans_le h1
  have wp : 0<W := zero_lt_one.trans_le w1
  have x0 : 0<X := Real.exp_pos _
  have t0 : 0<T := Real.exp_pos _
  have yp : 0<h := div_pos kp wp
  have ys : h≤1/64 := (div_le_self kp.le w1).trans ks
  have dpos : 0<δ := by dsimp [δ];positivity
  have ds : δ≤1 := by dsimp [δ];apply (div_le_one (by positivity)).2;exact one_le_pow₀ h1
  have step : δ+h≤2 := by linarith
  have q4 : H^2≤H^4 := by calc
    _ ≤ H^2*H^2 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ h1)
    _ = _ := by ring
  have w4 : W^2≤144*H^4 := calc
    _ ≤ (12*H)^2 := pow_le_pow_left₀ wp.le wh _
    _ = 144*H^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left q4 (by norm_num)
  have slow : (k/12)*H ≤ H^2*h := by
    change _≤H^2*(k/W)
    rw [←mul_div_assoc,le_div_iff₀ wp]
    nlinarith [mul_nonneg (mul_nonneg kp.le hp.le) (sub_nonneg.2 wh)]
  have left : X^(1-h)≤X*Real.exp (-(k/12)*H) := by
    rw [Real.rpow_def_of_pos x0,show Real.log X=H^2 from Real.log_exp _,show H^2*(1-h)=H^2+(-(H^2*h)) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) x0.le
  have xx : X^(1+δ)=X*Real.exp 1 := by
    rw [Real.rpow_def_of_pos x0,show Real.log X=H^2 from Real.log_exp _,
      show H^2*(1+δ)=H^2+1 by dsimp [δ];field_simp,Real.exp_add]
  have dt : 1/T≤Real.exp (-(k/12)*H) := by
    rw [one_div,show T⁻¹=Real.exp (-H) from (Real.exp_neg H).symm,Real.exp_le_exp]
    nlinarith [mul_nonneg hp.le (show 0≤1-k/12 by linarith)]
  have tw : weight T≤1/T := by
    unfold weight;rw [one_div]
    apply inv_anti₀ t0
    nlinarith [sq_nonneg (T-1)]
  have cap0 : 0≤cap := by unfold cap;positivity
  have mass0 := mass_nonneg
  let Z:=Real.exp (-(k/12)*H)
  have zp : 0<Z := Real.exp_pos _
  have first : C*W^2*X^(1-h)*cap*mass≤144*C*cap*mass*H^4*X*Z := by
    calc
      _ ≤ C*(144*H^4)*(X*Z)*cap*mass := by gcongr
      _ = _ := by ring
  have second : 2*(C*W^2*X^(1+δ)*cap*weight T)*(δ+h)≤576*C*Real.exp 1*cap*H^4*X*Z := by
    rw [xx]
    calc
      _ ≤ 2*(C*(144*H^4)*(X*Real.exp 1)*cap*Z)*2 := by
        have tw' : weight T≤Z := tw.trans dt
        have tw0 : 0≤weight T := by unfold weight;positivity
        gcongr
      _ = _ := by ring
  have third : 2*(D/δ^2*X^(1+δ)*cap)/T≤2*D*Real.exp 1*cap*H^4*X*Z := by
    rw [xx,show D/δ^2=D*H^4 by dsimp [δ];field_simp]
    calc
      _ = 2*(D*H^4*(X*Real.exp 1)*cap)*(1/T) := by ring
      _ ≤ 2*(D*H^4*(X*Real.exp 1)*cap)*Z := mul_le_mul_of_nonneg_left dt (by positivity)
      _ = _ := by ring
  exact ((add_le_add (add_le_add first second) third)).trans_eq (by ring)

#print axioms log_parameter
#print axioms rate
end ThreeCubesResearch.HBMTranslatedHeckePerronRateConstants
