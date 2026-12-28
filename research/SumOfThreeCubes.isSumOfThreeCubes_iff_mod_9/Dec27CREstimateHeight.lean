import Dec27CREstimateParity
import Dec28BalanceBridge

/-! Elementary comparisons for the normalized balanced seeds. -/
namespace ThreeCubesResearch.CubicBalance.CREstimate
open NormGrid EisensteinResidual QuadraticAlgebra

variable {n C D e k r : ℤ} {U : Vec ℤ} {T : Eis}

theorem scale_limits (f : Frame n k C D e) (ne : e≤4) :
    2*C≤k*D ∧ k^3≤2*D := by
  obtain ⟨pk,g,_⟩ := seed_large f
  have p := f.pos
  have pd := f.ratio.1
  have v := abs_nonneg n
  have above := le_abs_self n
  constructor
  · apply le_of_mul_le_mul_left _ p
    rw [mul_left_comm e 2,mul_left_comm e k,f.c,f.d]
    have := mul_nonneg (show 0≤k by omega) (show 0≤k^3-10*n by omega)
    linarith
  have t := mul_le_mul_of_nonneg_right ne pd.le
  rw [f.d] at t
  omega

theorem height_seed (h : Data n C D U) (q : (|n|+2)*D<C) :
    8*C≤C^3 ∧ C^3≤2*A n C D := by
  have pd := h.dpos
  have ph := abs_nonneg n
  have pc : 3≤C := by nlinarith
  constructor
  · nlinarith [mul_nonneg (show 0≤C by omega) (show 0≤C^2-8 by nlinarith)]
  have u := pow_lt_pow_left₀ q (by positivity) (by decide : (3:ℕ)≠0)
  rw [mul_pow] at u
  have v := mul_le_mul_of_nonneg_right
    (show -2*n≤(|n|+2)^3 by nlinarith [neg_le_abs n,pow_nonneg ph 3]) (show 0≤D^3 by positivity)
  unfold A
  linarith

theorem scale_le (f : Frame n k C D e) : e≤4 := by
  have c : IsCoprime (k^3-n) (9*k^4) :=
    (show IsCoprime (k^3-n) 9 by simpa using f.split.three.pow_right (n:=2)).mul_right
      f.cop.pow_right
  have cp := ResidualTransfer.cop_mod c f.residue.symm
  have d : e∣4 := cp.of_mul_right_left.symm.dvd_of_dvd_mul_right ⟨D,f.d.symm⟩
  exact Int.le_of_dvd (by decide : (0:ℤ)<4) d

theorem limit_norm (f : Frame n k C D e)
    (h : D^3*T.norm≤2*C^3) : T.norm≤(k^2)^2 := by
  have hp := (seed_large f).1
  have p : 1≤k := by omega
  have dp := f.ratio.1
  have cp := f.bounds.1
  have dk := (scale_limits f (scale_le f)).1
  have upper := pow_le_pow_left₀ (show 0≤2*C by omega) dk 3
  have kl := mul_le_mul_of_nonneg_left p (show 0≤D^3*k^3 by positivity)
  apply le_of_mul_le_mul_left _ (show 0<D^3 by positivity)
  linarith [show 0<C^3 by positivity]

theorem final_scale (f : Frame n k C D e) : 17920*k^3 < D^2 := by
  have dk := (scale_limits f (scale_le f)).2
  have hp := (seed_large f).1
  have p : 0<k := by omega
  have low := pow_le_pow_left₀ (show 0≤k^3 by positivity) dk 2
  have high := pow_lt_pow_left₀ hp (by decide) (by decide : (3:ℕ)≠0)
  have up := mul_lt_mul_of_pos_right high (show 0<k^3 by positivity)
  linarith [show 0<k^3 by positivity]

#print axioms scale_le
#print axioms final_scale
end ThreeCubesResearch.CubicBalance.CREstimate
