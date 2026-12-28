import Dec28SkewLower

/-! The inner parameter must grow at least as the three-halves power of the seed. -/
namespace ThreeCubesResearch.CubicBalance

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer

variable {n k e C D Y d r : ℤ} {U : Vec ℤ} {T V : Eis}
open CREstimate
variable {u : ℤ}

theorem Frame.nonzero_inner (f : Frame n k C D e) (hn : 1 < |n|) (u : ℤ) :
    3*k*n*e^5+(729*n^4*u)^2 ≠ 0 := by
  intro q
  have nz : n≠0 := abs_pos.mp (by omega)
  have dd : n∣k*e^5 := by
    refine ⟨-177147*n^6*u^2,?_⟩
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (3:ℤ)≠0) nz)
    linear_combination q
  obtain ⟨a,b,j⟩ := f.units.1.mul_right (f.units.2.1.pow_right (n:=5))
  have bad : n∣(1:ℤ) := by
    rw [←j]
    exact dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_right dd _)
  exact hn.not_ge (Int.le_of_dvd (by decide) (by simpa using bad))

theorem Row.inner_growth (w : Row n C D (A n C D*u) Y d T V U)
    (h : Data n C D U) (f : Frame n k C D e) (hn : 1 < |n|) :
    k^3≤2*(729*n^4*u)^2 := by
  have bound := Int.le_of_dvd (abs_pos.mpr (f.nonzero_inner hn u))
    (show k^3-n∣|3*k*n*e^5+(729*n^4*u)^2| by simpa using w.inner_dvd h f)
  have j := bound.trans (abs_add_le _ _)
  have pk := (seed_large f).1
  have fp := f.pos
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3),
    abs_of_pos (by omega : 0<k),abs_of_pos (by positivity : 0<e^5),
    show |(729*n^4*u)^2|=(729*n^4*u)^2 from abs_of_nonneg (sq_nonneg _)] at j
  have es : e^5≤1024 := by simpa using pow_le_pow_left₀ fp.le (scale_le f) 5
  have fbig := f.big
  have kq : 6146*|n|≤k^2 := by
    have sq := pow_le_pow_left₀ (by positivity) (show 80*|n|≤k by omega) 2
    nlinarith [sq_abs n]
  have z := mul_le_mul_of_nonneg_left kq (show 0≤k by omega)
  have v := mul_le_mul_of_nonneg_left es (show 0≤3*k*|n| by positivity)
  have t := le_mul_of_one_le_left (abs_nonneg n) (show 1≤k by omega)
  linarith only [j,z,v,t,le_abs_self n]

#print axioms Frame.nonzero_inner
#print axioms Row.inner_growth

end ThreeCubesResearch.CubicBalance
