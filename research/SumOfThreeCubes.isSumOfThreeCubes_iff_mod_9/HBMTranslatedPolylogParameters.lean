import HBMTranslatedSmallRangeSaving

/-! The HBM (4.4) exp(-c√(log L)) estimate is smaller than every polylog
on the actual choice L=X^(τ/2). This also supplies a dyadic cutoff allowing
the combined Fourier saving (and arbitrary fixed logarithmic accuracy). -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedPolylogParameters
open Filter

def tau (X : ℝ) := 1/(Real.log (Real.log X))^(1/6:ℝ)
def level (X : ℝ) := X^(tau X/2)

theorem log_level {X : ℝ} (xp : 0<X) :
    Real.log (level X)=Real.log X/(2*(Real.log (Real.log X))^(1/6:ℝ)) := by
  unfold level tau
  rw [Real.log_rpow xp]
  ring

/-- One-quarter of an exponential dominates the displayed cubic. This explicit
form avoids assuming a separate asymptotic about the slowly varying τ. -/
private theorem power_bridge {s α c : ℝ} (s1 : 1 ≤ s) (cp : 0<c)
    (large : 48*α^2/c^2≤ s) :
    (α*s)^2≤c^2*(Real.exp s/(2*s^(1/6:ℝ))) := by
  have sp := zero_lt_one.trans_le s1
  have small := Real.rpow_le_self_of_one_le s1 (by norm_num : (1/6:ℝ)≤1)
  have k := (div_le_iff₀ (sq_pos_of_pos cp)).1 large
  have ex := Real.pow_div_factorial_le_exp s sp.le 4
  norm_num at ex
  have s3 : 2*α^2*s^3 ≤ c^2*(s^4/24) := by
    nlinarith only [mul_le_mul_of_nonneg_right k (show 0≤ s^3 by positivity)]
  have dom : (α*s)^2*(2*s^(1/6:ℝ))≤2*α^2*s^3 := by
    calc
      _ ≤ (α*s)^2*(2*s) := by gcongr
      _ = _ := by ring
  rw [←mul_div_assoc]
  apply (le_div_iff₀ (show 0<2*s^(1/6:ℝ) by positivity)).2
  exact dom.trans (s3.trans (mul_le_mul_of_nonneg_left ex (sq_nonneg _)))

theorem decay {c : ℝ} (cp : 0<c) (k : ℕ) : ∀ᶠ X : ℝ in atTop,
    (Real.log X)^k * Real.exp (-c*Real.sqrt (Real.log (level X)))≤1 := by
  have logs := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [logs.eventually_ge_atTop 1,logs.eventually_ge_atTop (48*(k:ℝ)^2/c^2),
    Real.tendsto_log_atTop.eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with X one big logpos xp
  let s := Real.log (Real.log X)
  change 1 ≤ s at one
  have sq := power_bridge (α:=(k:ℝ)) one cp big
  have exp_s : Real.exp s=Real.log X := Real.exp_log logpos
  rw [exp_s,←log_level xp] at sq
  have l0 : 0≤Real.log (level X) := by rw [log_level xp];positivity
  have sr := Real.sq_sqrt l0
  have cmp : (k:ℝ)*s≤c*Real.sqrt (Real.log (level X)) :=
    (sq_le_sq₀ (by positivity : 0≤(k:ℝ)*s) (by positivity)).1 (by nlinarith only [sq,sr,congrArg (fun x : ℝ => c^2*x) sr])
  have re : (Real.log X)^k=Real.exp ((k:ℝ)*s) := by
    rw [Real.exp_nat_mul,exp_s]
  rw [re,←Real.exp_add,←Real.exp_zero]
  apply Real.exp_le_exp.2
  linarith

theorem dyadic {T : ℝ} (t1 : 1≤T) : ∃ h : ℕ,T<2*(2:ℝ)^h ∧ (2:ℝ)^h≤2*T := by
  let N := ⌈T⌉₊
  have p : 0<N := (Nat.one_le_ceil_iff.2 (zero_lt_one.trans_le t1))
  refine ⟨Nat.log 2 N,?_ ,?_⟩
  · have h := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    rw [pow_succ,mul_comm] at h
    exact (Nat.le_ceil T).trans_lt (by exact_mod_cast h)
  · have h : ((2^(Nat.log 2 N):ℕ):ℝ)≤N := Nat.cast_le.2 (Nat.pow_log_le_self 2 p.ne')
    push_cast at h
    have ceil := Nat.ceil_lt_add_one (zero_le_one.trans t1)
    change (N:ℝ)<_ at ceil
    linarith

theorem log_power_le_level (k : ℕ) : ∀ᶠ X : ℝ in atTop,(Real.log X)^k≤level X := by
  have logs := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [logs.eventually_ge_atTop 1,logs.eventually_ge_atTop (48*((k+1:ℕ):ℝ)^2),
    Real.tendsto_log_atTop.eventually_gt_atTop 1,eventually_gt_atTop (0:ℝ)] with X large big lp xp
  let s := Real.log (Real.log X)
  change 1 ≤ s at large
  have ex : Real.exp s=Real.log X := Real.exp_log (zero_lt_one.trans lp)
  have b := power_bridge (α:=((k+1:ℕ):ℝ)) (c:=1) large (by norm_num) (by simpa using big)
  rw [ex,←log_level xp] at b
  have a : 1≤((k+1:ℕ):ℝ)*s := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 k) large
  have c : (k:ℝ)*s≤((k+1:ℕ):ℝ)*s := by push_cast;linarith
  have ℓ := Real.rpow_pos_of_pos xp (tau X/2)
  apply (Real.log_le_log_iff (pow_pos (zero_lt_one.trans lp) k) ℓ).1
  rw [Real.log_pow]
  change (k:ℝ)*s≤Real.log (level X)
  exact c.trans ((le_self_pow₀ a (by decide : 2≠0)).trans (by simpa only [one_pow,one_mul] using b))

theorem choices {c : ℝ} (cp : 0<c) (k : ℕ) : ∀ᶠ X : ℝ in atTop,∃ h : ℕ,
    let Y := (2:ℝ)^h
    (Real.log X)^k<2*Y ∧ Y≤2*(Real.log X)^k ∧
    Y^192≤(Real.log X)^(192*(k+1)) ∧ Y^61≤level X ∧
    Y^352*Real.exp (-c*Real.sqrt (Real.log (level X)))≤1 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2,log_power_le_level (61*(k+1)),
    decay cp (352*(k+1))] with X log2 lv ew
  have lp : 1≤Real.log X := by linarith
  obtain ⟨h,lo,hi⟩ := dyadic (one_le_pow₀ lp (n:=k))
  refine ⟨h,lo,hi,?_ ,?_ ,?_⟩
  · have q : (2:ℝ)^h≤(Real.log X)^(k+1) := hi.trans (by rw [pow_succ,mul_comm];gcongr)
    simpa [←pow_mul,Nat.mul_comm] using pow_le_pow_left₀ (by positivity : (0:ℝ)≤2^h) q 192
  · have q : (2:ℝ)^h≤(Real.log X)^(k+1) := hi.trans (by rw [pow_succ,mul_comm];gcongr)
    apply (pow_le_pow_left₀ (by positivity) q 61).trans
    simpa [←pow_mul,Nat.mul_comm] using lv
  · have q : (2:ℝ)^h≤(Real.log X)^(k+1) := hi.trans (by rw [pow_succ,mul_comm];gcongr)
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) q 352) (Real.exp_pos _).le).trans
    simpa [←pow_mul,Nat.mul_comm] using ew

#print axioms choices
#print axioms decay
#print axioms dyadic
end ThreeCubesResearch.HBMTranslatedPolylogParameters
