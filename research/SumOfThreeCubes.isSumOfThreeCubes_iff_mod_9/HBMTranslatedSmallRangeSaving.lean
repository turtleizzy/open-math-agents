import HBMTranslatedClassCompletedEnergy
import HBMTranslatedSourceRange

/-! An explicit small-frequency saving from the HBM residue estimate.
Taking Q₀ = r² and the Möbius cutoff D = r¹⁰ uses only moduli at most
Q₀⁶. This weaker cutoff choice suffices for a fixed power saving. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedSmallRangeSaving
open HBMTranslatedClassCompletedEnergy

theorem small {D u H : ℕ} {r V J E Z : ℝ} (r1 : 1≤r) (vp : 0<V) (jp : 0≤J)
    (q : (2:ℝ)^u=r^2) (d : (D:ℝ)=r^10)
    (height : (H:ℝ)^3≤J*V) (ep : 0≤E) (err : E≤J*V/r^22) (mass : Z≤J*V) :
    (2^u:ℝ)^4*(lowBudget D u H E Z)^2 ≤ 8464*J^2*V^2/r^2 := by
  have rp : 0<r := zero_lt_one.trans_le r1
  have vr : 0≤J*V := mul_nonneg jp vp.le
  have b : 8*E≤8*(J*V/r^22) := by linarith
  have first : (r^2)^2*(r^10*(r^2)^3*(8*E))≤8*(J*V)/r := by
    calc
      _ ≤ (r^2)^2*(r^10*(r^2)^3*(8*(J*V/r^22))) := by gcongr
      _ = 8*(J*V)/r^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) rp (le_self_pow₀ r1 (by decide))
  have radi : Real.sqrt (6912*(H:ℝ)^3/r^10)*Real.sqrt Z ≤ 84*(J*V)/r^5 := by
    apply (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt mass) (Real.sqrt_nonneg _)).trans
    rw [←Real.sqrt_mul (by positivity)]
    apply (Real.sqrt_le_iff).2 ⟨by positivity,?_⟩
    have en := mul_le_mul_of_nonneg_right height vr
    have he : 6912*((H:ℝ)^3*(J*V))≤7056*((J*V)*(J*V)) := by nlinarith only [en,sq_nonneg (J*V)]
    field_simp [rp.ne'];nlinarith only [mul_le_mul_of_nonneg_right height jp,show 0≤J^2*V by positivity]
  have second : (r^2)^2*(Real.sqrt (6912*(H:ℝ)^3/r^10)*Real.sqrt Z)≤84*(J*V)/r := by
    apply (mul_le_mul_of_nonneg_left radi (by positivity)).trans_eq
    field_simp
  have main : ((2:ℝ)^u)^2*lowBudget D u H E Z ≤ 92*J*V/r := by
    dsimp only [lowBudget]
    rw [q,d,mul_add]
    linarith only [first,second,show 8*(J*V)/r+84*(J*V)/r=92*J*V/r by ring]
  have nn : 0≤lowBudget D u H E Z := by dsimp only [lowBudget];positivity
  have hi := pow_le_pow_left₀ (show 0≤((2:ℝ)^u)^2*lowBudget D u H E Z by positivity) main 2
  calc
    _ = (((2:ℝ)^u)^2*lowBudget D u H E Z)^2 := by ring
    _ ≤ _ := hi
    _ = _ := by rw [div_pow];ring

/-- At the dyadic choice Q₀=Y³², D=Y¹⁶⁰, the complete Fourier estimate is
O(XV Y⁻¹⁵). This is sufficient after the Y⁷ square-root loss in (4.16). -/
theorem joined {u v S D H : ℕ} {X V τ Y C J E Z P K : ℝ}
    (x1 : 1≤X) (vx : X≤V) (vbound : V≤X^(3/2-τ)) (t0 : 0≤τ) (t1 : τ≤1/4)
    (y1 : 1≤Y) (cp : 0≤C) (jp : 0≤J) (kp : 0≤K) (pp : 0≤P)
    (q : (2:ℝ)^u=Y^32) (d : (D:ℝ)=Y^160)
    (side : (S:ℝ)≤C*V^(1/3:ℝ)) (endpoint : (2:ℝ)^v≤C*(V*Y^15/X+V^(1/6:ℝ)))
    (divs : (HBMTranslatedDyadicEnergies.tauMax (2^(v+1)):ℝ)≤X^(τ/6))
    (sizes : Y^61*X^(-τ/2)≤1) (coeff : P*V≤J*X*Y)
    (height : (H:ℝ)^3≤J*V) (ep : 0≤E) (err : E≤J*V/Y^352) (mass : Z≤J*V) :
    P*(2^u:ℝ)^4*(lowBudget D u H E Z)^2+
      P*K*Z*HBMTranslatedCompletedEnergy.largeBudget u v S ≤
      (8464*J^3+148160*K*J^2*C^3)*X*V/Y^15 := by
  have yp := zero_lt_one.trans_le y1
  have xp := zero_lt_one.trans_le x1
  have vp := xp.trans_le vx
  have sm := small (r:=Y^16) (one_le_pow₀ y1) vp jp
    (q.trans (by ring)) (d.trans (by ring)) height ep (by simpa only [←pow_mul] using err) mass
  have se : ((2:ℝ)^u)^4*(lowBudget D u H E Z)^2≤8464*J^2*V^2/Y^32 := by
    simpa only [←pow_mul] using sm
  have ycmp : Y^16≤Y^32 := pow_le_pow_right₀ y1 (by decide)
  have s0 := mul_le_mul_of_nonneg_left se pp
  have bs : P*(2^u:ℝ)^4*(lowBudget D u H E Z)^2≤8464*J^3*X*V/Y^15 := by
    calc
      _ ≤ P*(8464*J^2*V^2/Y^32) := by simpa only [mul_assoc] using s0
      _ ≤ P*(8464*J^2*V^2/Y^16) := by gcongr
      _ = (P*V)*(8464*J^2*V/Y^16) := by ring
      _ ≤ (J*X*Y)*(8464*J^2*V/Y^16) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by field_simp
  have eq : (Real.sqrt 2)^u=Y^16 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).1
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num),q];ring
  have abc := HBMTranslatedSourceRange.source_budget (u:=u) x1 vx vbound t0 t1 y1 cp side endpoint divs
  have arc : 128/(Real.sqrt 2)^u+148032*Y^45*X^(-τ/2)≤148160/Y^16 := by
    rw [eq]
    apply (le_div_iff₀ (pow_pos yp 16)).2
    have same : (128/Y^16+148032*Y^45*X^(-τ/2))*Y^16=128+148032*(Y^61*X^(-τ/2)) := by field_simp
    rw [same];linarith
  have abe := abc.trans (mul_le_mul_of_nonneg_left arc (by positivity))
  have hi : P*K*Z*HBMTranslatedCompletedEnergy.largeBudget u v S ≤148160*K*J^2*C^3*X*V/Y^15 := by
    have pos : 0≤HBMTranslatedCompletedEnergy.largeBudget u v S := by dsimp only [HBMTranslatedCompletedEnergy.largeBudget];positivity
    calc
      _ ≤ P*K*(J*V)*HBMTranslatedCompletedEnergy.largeBudget u v S := by gcongr
      _ ≤ P*K*(J*V)*(C^3*V*(148160/Y^16)) := by gcongr
      _ = (P*V)*(148160*K*J*C^3*V/Y^16) := by ring
      _ ≤ (J*X*Y)*(148160*K*J*C^3*V/Y^16) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ = _ := by field_simp
  exact (add_le_add bs hi).trans_eq (by ring)

#print axioms joined
#print axioms small
end ThreeCubesResearch.HBMTranslatedSmallRangeSaving
