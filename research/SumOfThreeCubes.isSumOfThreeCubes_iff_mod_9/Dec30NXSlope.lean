import Dec30NXFloor

/-! Displacement, sum and cubic residual exponents of exchange rows. -/

namespace ThreeCubesResearch.NX
open ICN

set_option maxHeartbeats 2000000

namespace Exchange
open Real

variable {n t B w r A : ℤ}

private theorem center_log {b u a : ℝ} (hb : 0<b) (hu : 0<u) (ha : 0<a)
    (h : b^8*u^9 ≤ 96*a) : 8*log b+9*log u ≤ 7+log a := by
  have d := Real.log_le_log (show 0 < b^8*u^9 by positivity) h
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) ha.ne',
    log_pow,log_pow] at d
  have v := Real.log_le_log (by norm_num) (show (96:ℝ) ≤ 2^7 by norm_num)
  rw [log_pow] at v
  norm_num at d v
  linarith only [d,v,ICN.log_two]

private theorem cubic_log {b u v : ℝ} (hb : 0<b) (hu : 0<u) (hv : 0<v)
    (s : ℕ) (h : v ≤ b^s*u^3) :
    log v ≤ (s:ℝ)*log b+3*log u := by
  have d := Real.log_le_log hv h
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at d
  simpa using d

theorem Data.estimates (h : Data n B t w r A) :
    (8*rho+9)*log (j B w) ≤ (rho+3)*log A+72 ∧
    (8*rho+9)*log (c B w) ≤ (2*rho+3)*log A+75 ∧
    (8*rho+9)*log (3*(c B w:ℝ)*(j B w:ℝ)) ≤ (3*rho+6)*log A+147 := by
  obtain ⟨i,k,l,_⟩ := h.basis
  obtain ⟨lo,ta⟩ := h.lower
  obtain ⟨cp,jp,ju⟩ := h.upper
  have t0 : 0<t := by omega
  have a0 : 0<A := by omega
  have b0 : 0<(B:ℝ) := by positivity
  have u0 : 0<(t:ℝ) := by positivity
  have base := center_log b0 u0 (show 0<(A:ℝ) by positivity) (by exact_mod_cast lo)
  have s := h.large.slope
  unfold size at s
  rw [abs_of_pos t0,abs_of_pos h.hB] at s
  have cu : c B w ≤ B^2*t^3 := by
    unfold c
    have hw := h.hw
    have hn := h.hn
    nlinarith only [mul_le_mul_of_nonneg_left (show 9*w≤t^3 by omega) (sq_nonneg B)]
  have cj : 3*j B w ≤ B*t^3 := by
    unfold j
    have hw := h.hw
    have hn := h.hn
    nlinarith only [mul_le_mul_of_nonneg_left (show 9*w≤t^3 by omega) h.hB.le]
  have cR := cubic_log b0 u0 (show 0<(c B w:ℝ) by positivity) 2 (by exact_mod_cast cu)
  have jR := cubic_log b0 u0 (show 0<(j B w:ℝ) by positivity) 1 (by simpa using
    (show (j B w:ℝ) ≤ (B:ℝ)*(t:ℝ)^3 by exact_mod_cast ju))
  have kR := cubic_log b0 u0 (show 0<3*(j B w:ℝ) by positivity) 1 (by simpa using
    (show 3*(j B w:ℝ) ≤ (B:ℝ)*(t:ℝ)^3 by exact_mod_cast cj))
  norm_num at cR jR kR
  obtain ⟨ll,ul⟩ := rho_bounds
  have f : 0≤8*rho+9 := by linarith
  have cx : (8*rho+9)*log (c B w) ≤ (2*rho+3)*log A+75 := by
    linarith only [mul_le_mul_of_nonneg_left cR f,mul_le_mul_of_nonneg_left base
      (show 0≤2*rho+3 by linarith),s,ul]
  have fx (x : ℝ) (xR : log x ≤ log B+3*log t) :
      (8*rho+9)*log x ≤ (rho+3)*log A+72 := by
    linarith only [mul_le_mul_of_nonneg_left xR f,mul_le_mul_of_nonneg_left base
      (show 0≤rho+3 by linarith),s,ul]
  refine ⟨fx _ jR,cx,?_⟩
  rw [show 3*(c B w:ℝ)*(j B w:ℝ)=(c B w:ℝ)*(3*(j B w:ℝ)) by ring,
    log_mul (by positivity) (by positivity)]
  linarith only [cx,fx _ kR]

#print axioms Data.estimates

end Exchange

end ThreeCubesResearch.NX
