import HBMTranslatedHeckeNonquadraticPrimePNT

/-! Optimizing the transition width in the Mellin cutoff. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeSharpRate

def loss (d : ℝ) := 6*(Real.log 2+1)*(24/(d/2)^4)

theorem rate {B c d H : ℝ} (B0 : 0≤B) (dp : 0<d) (ds : d≤1) (dc : 2*d≤c) (h1 : 1≤H) :
    let X:=Real.exp (H^2)
    let b:=Real.exp (-d*H)
    B*Real.exp (H^2-c*H)/b+(b*X+1)*3*Real.log (2*X)≤(B+loss d)*Real.exp (H^2-d/2*H) := by
  intro X b
  have hp:=zero_lt_one.trans_le h1
  have xp : 0<X := Real.exp_pos _
  have bp : 0<b := Real.exp_pos _
  have l0 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have h2 : 1≤H^2 := one_le_pow₀ h1
  have h4 : H^2≤H^4 := by simpa only [show (4:ℕ)=2*2 by decide,pow_mul] using
    (le_self_pow₀ h2 (by norm_num : (2:ℕ)≠0))
  have be : 1≤b*X := by
    dsimp only [b,X];rw [←Real.exp_add]
    apply Real.one_le_exp
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 h1),mul_nonneg hp.le (sub_nonneg.2 ds)]
  have main : B*Real.exp (H^2-c*H)/b≤B*Real.exp (H^2-d/2*H) := by
    rw [mul_div_assoc];dsimp only [b];rw [←Real.exp_sub]
    apply mul_le_mul_of_nonneg_left _ B0
    rw [Real.exp_le_exp]
    nlinarith [mul_nonneg hp.le (sub_nonneg.2 dc),mul_nonneg dp.le hp.le]
  have ln : Real.log (2*X)=Real.log 2+H^2 := by rw [Real.log_mul (by norm_num) xp.ne'];exact congrArg _ (Real.log_exp _)
  have poly : Real.log (2*X)≤(Real.log 2+1)*H^4 := by
    rw [ln];nlinarith [mul_nonneg l0 (sub_nonneg.2 (h2.trans h4))]
  have tail : (b*X+1)*3*Real.log (2*X)≤loss d*Real.exp (H^2-d/2*H) := by
    calc
      _ ≤ (2*(b*X))*3*((Real.log 2+1)*H^4) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by linarith : b*X+1≤2*(b*X)) (by norm_num)) poly
          (by rw [ln];positivity) (by positivity)
      _ = (6*(Real.log 2+1)*X)*(H^4*Real.exp (-d*H)) := by dsimp only [b];ring
      _ ≤ (6*(Real.log 2+1)*X)*((24/(d/2)^4)*Real.exp (-(d/2)*H)) :=
        mul_le_mul_of_nonneg_left (HBMTranslatedHeckeNonquadraticPrimePNT.absorb dp hp.le) (by positivity)
      _ = _ := by dsimp only [loss,X];rw [sub_eq_add_neg,Real.exp_add];ring
  calc
    _ ≤ B*Real.exp (H^2-d/2*H)+loss d*Real.exp (H^2-d/2*H) := add_le_add main tail
    _ = _ := by ring

#print axioms rate
end ThreeCubesResearch.HBMTranslatedHeckeSharpRate
