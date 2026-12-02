import HBMTranslatedDivisorBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Uniform divisor-function losses at the variable sieve parameter
τ=(log log X)^(-1/6), for the primitive Type I estimates. -/
namespace ThreeCubesResearch.HBMTranslatedVariableLoss
open HBMTranslatedDivisorBound Filter Topology

private theorem two_pow (k : ℕ) : (2:ℝ)^k≤Real.exp (k:ℝ) := by
  have b : (2:ℝ)≤Real.exp 1 := by have := Real.add_one_le_exp 1;linarith
  simpa [←Real.exp_nat_mul] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) b k

/-- Finite explicit choices: k=ceil(u)^2 absorbs the divisor function into
an arbitrary small multiple of 1/u, once u^6≤log log X and u is large. -/
theorem finite_bound {X u A ε : ℝ} (large : 4≤u) (X1 : 1<X)
    (logcond : u^6≤Real.log (Real.log X)) (ep : 0<ε) (l : ℕ)
    (budget : (l:ℝ)*(A+1)≤ε*u) {n : ℕ} (np : 0<n) (upper : (n:ℝ)≤X^A) :
    (n.divisors.card:ℝ)^l≤X^(ε/u) := by
  let j : ℕ := ⌈u⌉₊
  let k : ℕ := j^2
  have up : 0<u := by linarith
  have xp : 0<X := by linarith
  have logp := Real.log_pos X1
  have j₀ : u≤(j:ℝ) := Nat.le_ceil u
  have j₁ : (j:ℝ)≤u+1 := (Nat.ceil_lt_add_one up.le).le
  have kp : 0<k := pow_pos ((Nat.one_le_ceil_iff.2 up).trans' (by decide : 0<1)) _
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have k0 : u^2≤(k:ℝ) := by dsimp [k];push_cast;gcongr
  have jhi : (j:ℝ)≤2*u := by linarith
  have k1 : 3*(k:ℝ)≤u^6 := by
    have hj2 := pow_le_pow_left₀ (Nat.cast_nonneg j) jhi 2
    have hu2 : 12≤u^2 := by nlinarith
    have hu4 : 12≤u^4 := by nlinarith [sq_nonneg (u^2-12),sq_nonneg u]
    have h := mul_le_mul_of_nonneg_left hu4 (sq_nonneg u)
    dsimp [k]
    push_cast
    nlinarith
  let C : ℕ := (k^k)^(2^k)
  have cap : (C:ℝ)≤X := by
    have t : (C:ℝ)≤(2:ℝ)^(2^(3*k):ℕ) := by exact_mod_cast constant_cutoff k
    apply t.trans ((two_pow _).trans _)
    have e : ((2^(3*k):ℕ):ℝ)≤Real.exp (u^6) := by
      push_cast
      apply (two_pow _).trans
      apply Real.exp_le_exp.2
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using k1
    apply (Real.exp_le_exp.2 e).trans
    have ll := Real.exp_le_exp.2 logcond
    rw [Real.exp_log logp] at ll
    simpa only [Real.exp_log xp] using Real.exp_le_exp.2 ll
  have T : 0<(n.divisors.card:ℝ) := by
    exact_mod_cast Finset.card_pos.2 (show n.divisors.Nonempty from ⟨1,Nat.mem_divisors.2 ⟨one_dvd _,np.ne'⟩⟩)
  have bound : (n.divisors.card:ℝ)^k≤X*X^A := by
    have h : (n.divisors.card:ℝ)^k≤(C:ℝ)*n := by exact_mod_cast tau_pow np.ne' kp
    exact h.trans (mul_le_mul cap upper (Nat.cast_nonneg _) xp.le)
  have lbound := Real.log_le_log (pow_pos T _) bound
  rw [Real.log_pow,Real.log_mul xp.ne' (Real.rpow_pos_of_pos xp _).ne',Real.log_rpow xp] at lbound
  apply (Real.log_le_log_iff (pow_pos T _) (Real.rpow_pos_of_pos xp _)).1
  rw [Real.log_pow,Real.log_rpow xp]
  have s1 : Real.log (n.divisors.card:ℝ)≤((A+1)*Real.log X)/(k:ℝ) := (le_div_iff₀ kr).2 (by linarith)
  have s2 : ((l:ℝ)*(A+1))/(k:ℝ)≤ε/u := by
    apply (div_le_div_iff₀ kr up).2
    calc
      _ ≤ (ε*u)*u := mul_le_mul_of_nonneg_right budget up.le
      _ = ε*u^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k0 ep.le
  calc
    _ ≤ (l:ℝ)*(((A+1)*Real.log X)/(k:ℝ)) := mul_le_mul_of_nonneg_left s1 (Nat.cast_nonneg _)
    _ = ((l:ℝ)*(A+1)/(k:ℝ))*Real.log X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right s2 logp.le

/-- Uniform in every integer 1≤n≤X^A. This sharpens a fixed-epsilon
divisor loss enough to compare with the shrinking τ used in HBM (4.2). -/
theorem variable_bound (A : ℝ) {ε : ℝ} (ep : 0<ε) (l : ℕ) :
    ∀ᶠ X : ℝ in atTop,∀ n : ℕ,0<n → (n:ℝ)≤X^A →
      (n.divisors.card:ℝ)^l ≤ X^(ε/(Real.log (Real.log X))^(1/6:ℝ)) := by
  have lg := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have pow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp lg
  filter_upwards [pow.eventually_ge_atTop 4,pow.eventually_ge_atTop (((l:ℝ)*(A+1))/ε),lg.eventually_gt_atTop 0,eventually_gt_atTop (1:ℝ)] with X four bud pos X1
  intro n np upper
  let u := (Real.log (Real.log X))^(1/6:ℝ)
  change 0<Real.log (Real.log X) at pos
  have eq : u^(6:ℕ)=Real.log (Real.log X) := by
    dsimp only [u]
    rw [←Real.rpow_mul_natCast pos.le]
    norm_num
  apply finite_bound four X1 eq.le ep l _ np upper
  change ((l:ℝ)*(A+1))/ε≤u at bud
  exact ((div_le_iff₀ ep).1 bud).trans_eq (mul_comm _ _)
#print axioms finite_bound
#print axioms variable_bound
end ThreeCubesResearch.HBMTranslatedVariableLoss
