import HBMTranslatedAllIdealMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A divisor bound for individual number-field ideals on the varying
HBM sieve scale. The proof uses explicitly uniform harmonic moments at an
increasing integer exponent, with no splitting restriction on primes. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealVariableLoss
open Finset HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedAllIdealMoments Filter
variable (K : Type*) [Field K] [NumberField K]

private theorem harmonic_one (I : NZ K) (k : ℕ) :
    ((divs K I).card:ℝ)^k/(norm K I:ℝ)≤harmonic K (norm K I) k :=
  single_le_sum (f:=fun i => ((divs K i).card:ℝ)^k/(norm K i:ℝ)) (fun i _ => by positivity) ((mem_below I).2 le_rfl)

private theorem tau_pos (I : NZ K) : (0:ℝ)<(divs K I).card := by
  exact_mod_cast card_pos.2 ⟨I,(mem_divs K _ _).2 dvd_rfl⟩

/-- Uniformly for arbitrary powers of the divisor function and all ideals
up to `X^A`, one can use an arbitrarily small multiple of τ in the exponent. -/
theorem variable_bound (A : ℝ) (ap : 0≤A) {ε : ℝ} (ep : 0<ε) (l : ℕ) :
    ∀ᶠ X : ℝ in atTop,∀ I : NZ K,(norm K I:ℝ)≤X^A →
      ((divs K I).card:ℝ)^l ≤ X^(ε/(Real.log (Real.log X))^(1/6:ℝ)) := by
  obtain ⟨C,cp,mom⟩ := moments K
  let C' := max 1 C*(A/Real.log 2+1)
  have log2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have cp' : 0<C' := mul_pos (zero_lt_one.trans_le (le_max_left ..)) (by positivity)
  have c1 : 1≤C' := one_le_mul_of_one_le_of_one_le (le_max_left ..) (by linarith [div_nonneg ap log2.le])
  have logs := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have upow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp logs
  filter_upwards [upow.eventually_ge_atTop 4,upow.eventually_ge_atTop (((l:ℝ)*(A+1))/ε),
    logs.eventually_ge_atTop (Real.log C'),logs.eventually_ge_atTop 16,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with X high budget ccut s16 lx X1
  intro I size
  let s := Real.log (Real.log X)
  let u := s^(1/6:ℝ)
  let k := ⌈u^2⌉₊
  let N := norm K I
  have xp := zero_lt_one.trans X1
  have sp : 0<s := by change 16≤ s at s16;linarith
  have up : 0<u := Real.rpow_pos_of_pos sp _
  have pow6 : u^6=s := by dsimp [u];rw [←Real.rpow_mul_natCast sp.le];norm_num
  change 4≤u at high
  have kmin : u^2≤(k:ℝ) := Nat.le_ceil _
  have kp : (0:ℝ)<k := (sq_pos_of_pos up).trans_le kmin
  have ks : (k:ℝ)≤s/2 := by
    have hi : (k:ℝ)<u^2+1 := Nat.ceil_lt_add_one (sq_nonneg _)
    have fourth : 4≤u^4 := by nlinarith [sq_nonneg (u^2-4),sq_nonneg u]
    have fourth' := mul_le_mul_of_nonneg_left fourth (sq_nonneg u)
    rw [←pow6];nlinarith
  have ek : ((2^k:ℕ):ℝ)≤Real.exp (s/2) := by
    push_cast
    have two : (2:ℝ)≤Real.exp 1 := by have := Real.add_one_le_exp 1;linarith
    have term := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) two k
    rw [←Real.exp_nat_mul,mul_one] at term
    exact term.trans (Real.exp_le_exp.2 ks)
  have et : 2*s≤Real.exp (s/2) := by
    have h := Real.pow_div_factorial_le_exp (s/2) (by positivity) 2
    norm_num at h
    change 16≤ s at s16
    nlinarith [mul_nonneg (show 0≤s-16 by linarith) sp.le]
  have nr : 0<(N:ℝ) := by exact_mod_cast positive I
  have cap : (Nat.log 2 N:ℝ)≤A*Real.log X/Real.log 2 := by
    have natle : (2:ℝ)^(Nat.log 2 N)≤(N:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (positive I).ne'
    have h := Real.log_le_log (by positivity) (natle.trans size)
    rw [Real.log_pow,Real.log_rpow xp] at h
    exact (le_div_iff₀ log2).2 h
  have base : C*((Nat.log 2 N:ℝ)+1)≤C'*Real.log X := by
    calc
      _ ≤ max 1 C*(A*Real.log X/Real.log 2+1) := by gcongr;exact le_max_right ..
      _ ≤ max 1 C*((A/Real.log 2+1)*Real.log X) := by apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one (le_max_left ..));calc
        _ ≤ A*Real.log X/Real.log 2 + Real.log X := by linarith
        _ = _ := by ring
      _ = _ := by dsimp [C'];ring
  have eval : (C*((Nat.log 2 N:ℝ)+1))^(2^k)≤X := by
    apply (pow_le_pow_left₀ (by positivity) base _).trans
    apply (Real.log_le_log_iff (pow_pos (mul_pos cp' (by linarith)) _) xp).1
    rw [Real.log_pow,Real.log_mul cp'.ne' (Real.log_pos X1).ne']
    change ((2^k:ℕ):ℝ)*(Real.log C'+s)≤Real.log X
    have b : Real.log C'+s≤Real.exp (s/2) := (by change Real.log C'≤s at ccut;linarith : Real.log C'+s≤2*s).trans et
    calc
      _ ≤ Real.exp (s/2)*Real.exp (s/2) := mul_le_mul ek b (add_nonneg (Real.log_nonneg c1) sp.le) (Real.exp_pos _).le
      _ = Real.log X := by rw [←Real.exp_add,show s/2+s/2=s by ring,Real.exp_log (Real.log_pos X1)]
  have bound := (harmonic_one K I k).trans ((mom N k).trans eval)
  have tau : 0<((divs K I).card:ℝ) := tau_pos K I
  have h1 := (div_le_iff₀ nr).1 bound
  have h2 : ((divs K I).card:ℝ)^k≤ X*X^A := h1.trans (mul_le_mul_of_nonneg_left size xp.le)
  have hlog := Real.log_le_log (pow_pos tau _) h2
  rw [Real.log_pow,Real.log_mul xp.ne' (Real.rpow_pos_of_pos xp _).ne',Real.log_rpow xp] at hlog
  have tauLog : Real.log ((divs K I).card:ℝ)≤((A+1)*Real.log X)/(k:ℝ) := (le_div_iff₀ kp).2 (by linarith)
  have fit : (l:ℝ)*(A+1)/(k:ℝ)≤ε/u := by
    apply (div_le_div_iff₀ kp up).2
    change (l:ℝ)*(A+1)/ε≤u at budget
    have bd := (div_le_iff₀ ep).1 budget
    exact (mul_le_mul_of_nonneg_right bd up.le).trans ((by ring : u*ε*u=ε*u^2).le.trans (mul_le_mul_of_nonneg_left kmin ep.le))
  apply (Real.log_le_log_iff (pow_pos tau _) (Real.rpow_pos_of_pos xp _)).1
  rw [Real.log_pow,Real.log_rpow xp]
  calc
    _ ≤ (l:ℝ)*(((A+1)*Real.log X)/(k:ℝ)) := mul_le_mul_of_nonneg_left tauLog (Nat.cast_nonneg _)
    _ = ((l:ℝ)*(A+1)/(k:ℝ))*Real.log X := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right fit (Real.log_pos X1).le

#print axioms variable_bound
end ThreeCubesResearch.HBMTranslatedIdealVariableLoss
