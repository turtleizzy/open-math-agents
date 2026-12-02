import HBMTranslatedPolylogParameters

/-! A single moving cutoff for the large wedge-content tail and the Type II
Fourier comparison. The extra factor X^(τ/48) in the variable part of
the cutoff absorbs individual ideal-divisor losses. The three-dimensional
large sieve still supplies an arbitrary fixed logarithmic saving. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedWideCutoff
open Filter HBMTranslatedPolylogParameters HBMTranslatedDyadicEnergies
  HBMTranslatedCompletedEnergy HBMTranslatedClassCompletedEnergy

def cutoff (X V τ : ℝ) := V*X^(τ/48)/X+V^(1/6:ℝ)

theorem budget {u v S : ℕ} {X V τ C : ℝ} (x1 : 1≤X) (vx : X≤V)
    (vbound : V≤X^(3/2-τ)) (t0 : 0≤τ) (t1 : τ≤1/4) (cp : 0≤C)
    (side : (S:ℝ)≤C*V^(1/3:ℝ)) (endpoint : (2:ℝ)^v≤C*cutoff X V τ)
    (divs : (tauMax (2^(v+1)):ℝ)≤X^(τ/6)) :
    largeBudget u v S ≤ C^3*V*(128/(Real.sqrt 2)^u+148032*X^(-(7/16)*τ)) := by
  let Y := X^(τ/720)
  have xp := zero_lt_one.trans_le x1
  have y1 : 1≤Y := Real.one_le_rpow x1 (by positivity)
  have y15 : Y^15=X^(τ/48) := by dsimp only [Y];rw [←Real.rpow_mul_natCast xp.le];congr 1;ring
  have e : (2:ℝ)^v≤C*(V*Y^15/X+V^(1/6:ℝ)) := by rw [y15];exact endpoint
  have b := HBMTranslatedSourceRange.source_budget (u:=u) x1 vx vbound t0 t1 y1 cp side e divs
  have y45 : Y^45*X^(-τ/2)=X^(-(7/16)*τ) := by
    dsimp only [Y];rw [←Real.rpow_mul_natCast xp.le,←Real.rpow_add xp];congr 1;ring
  apply b.trans_eq
  rw [←y45];ring

/-- The same final combined saving as HBMTranslatedSmallRangeSaving.joined is available
for the enlarged cutoff, using the original polylogarithmic scale condition. -/
theorem joined {u v S D H : ℕ} {X V τ Y C J E Z P K : ℝ}
    (x1 : 1≤X) (vx : X≤V) (vbound : V≤X^(3/2-τ)) (t0 : 0≤τ) (t1 : τ≤1/4)
    (y1 : 1≤Y) (cp : 0≤C) (jp : 0≤J) (kp : 0≤K) (pp : 0≤P)
    (q : (2:ℝ)^u=Y^32) (d : (D:ℝ)=Y^160)
    (side : (S:ℝ)≤C*V^(1/3:ℝ)) (endpoint : (2:ℝ)^v≤C*cutoff X V τ)
    (divs : (tauMax (2^(v+1)):ℝ)≤X^(τ/6))
    (sizes : Y^61≤X^(τ/2)) (coeff : P*V≤J*X*Y)
    (height : (H:ℝ)^3≤J*V) (ep : 0≤E) (err : E≤J*V/Y^352) (mass : Z≤J*V) :
    P*(2^u:ℝ)^4*(lowBudget D u H E Z)^2+P*K*Z*largeBudget u v S ≤
      (8464*J^3+148160*K*J^2*C^3)*X*V/Y^15 := by
  have yp := zero_lt_one.trans_le y1
  have xp := zero_lt_one.trans_le x1
  have vp := xp.trans_le vx
  have sm := HBMTranslatedSmallRangeSaving.small (r:=Y^16) (one_le_pow₀ y1) vp jp
    (q.trans (by ring)) (d.trans (by ring)) height ep (by simpa only [←pow_mul] using err) mass
  have se : ((2:ℝ)^u)^4*(lowBudget D u H E Z)^2≤8464*J^2*V^2/Y^32 := by
    simpa only [←pow_mul] using sm
  have ycmp : Y^16≤Y^32 := pow_le_pow_right₀ y1 (by decide)
  have bs : P*(2^u:ℝ)^4*(lowBudget D u H E Z)^2≤8464*J^3*X*V/Y^15 := by
    calc
      _ ≤ P*(8464*J^2*V^2/Y^32) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left se pp
      _ ≤ P*(8464*J^2*V^2/Y^16) := by gcongr
      _ = (P*V)*(8464*J^2*V/Y^16) := by ring
      _ ≤ (J*X*Y)*(8464*J^2*V/Y^16) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by field_simp
  have eq : (Real.sqrt 2)^u=Y^16 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num),q];ring
  have b := budget (u:=u) x1 vx vbound t0 t1 cp side endpoint divs
  have opp : Y^16≤X^((7/16)*τ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [←pow_mul,←Real.rpow_mul_natCast xp.le]
    apply ((pow_le_pow_right₀ y1 (by decide : 16*2≤61)).trans sizes).trans
    apply Real.rpow_le_rpow_of_exponent_le x1;norm_num;linarith
  have keep : X^(-(7/16)*τ)≤1/Y^16 := by
    rw [neg_mul,Real.rpow_neg xp.le,←one_div]
    exact one_div_le_one_div_of_le (pow_pos yp _) opp
  have arc : 128/(Real.sqrt 2)^u+148032*X^(-(7/16)*τ)≤148160/Y^16 := by
    rw [eq];linarith only [mul_le_mul_of_nonneg_left keep (by norm_num : (0:ℝ)≤148032),
      show 148160/Y^16=128/Y^16+148032*(1/Y^16) by ring]
  have abe := b.trans (mul_le_mul_of_nonneg_left arc (by positivity))
  have hi : P*K*Z*largeBudget u v S≤148160*K*J^2*C^3*X*V/Y^15 := by
    have pos : 0≤largeBudget u v S := by dsimp only [largeBudget];positivity
    calc
      _ ≤ P*K*(J*V)*largeBudget u v S := by gcongr
      _ ≤ P*K*(J*V)*(C^3*V*(148160/Y^16)) := by gcongr
      _ = (P*V)*(148160*K*J*C^3*V/Y^16) := by ring
      _ ≤ (J*X*Y)*(148160*K*J*C^3*V/Y^16) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by field_simp
  exact (add_le_add bs hi).trans_eq (by ring)

/-- X^(τ/96) eventually absorbs every fixed power of log X. -/
theorem absorbs (k : ℕ) : ∀ᶠ X : ℝ in atTop,(Real.log X)^k≤X^(tau X/96) := by
  filter_upwards [log_power_le_level (k*48),Real.tendsto_log_atTop.eventually_gt_atTop 0,
    eventually_gt_atTop (0:ℝ)] with X bound lp xp
  apply le_of_pow_le_pow_left₀ (by decide : 48≠0) (Real.rpow_nonneg xp.le _)
  rw [←pow_mul,←Real.rpow_mul_natCast xp.le,show tau X/96*(48:ℕ)=tau X/2 by push_cast;ring]
  exact bound

#print axioms budget
#print axioms joined
#print axioms absorbs
end ThreeCubesResearch.HBMTranslatedWideCutoff
