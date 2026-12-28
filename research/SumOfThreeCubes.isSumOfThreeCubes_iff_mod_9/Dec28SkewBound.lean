import Dec28SkewThree
import Dec27CREstimate

/-! Any exact row above the balanced norm range must approach the excluded projection line. -/
namespace ThreeCubesResearch.CubicBalance

variable {a b s K r C : ℤ}

theorem angle_bound (p : 0<a) (hi : 2*a<b) (hs : 1≤|s|) (pk : 1≤K)
    (pc : 0<C) (h : |a-b*s| * |r|≤28*C*(a+2*b*K)) :
    |s| * |r|≤140*C*K := by
  have pb : 0<b := by omega
  have m := le_mul_of_one_le_right pb.le hs
  have t := abs_sub_abs_le_abs_sub (b*s) a
  rw [abs_mul,abs_of_pos pb,abs_of_pos p,abs_sub_comm] at t
  have q : b*|s|≤2*|a-b*s| := by omega
  have j := mul_le_mul_of_nonneg_right q (abs_nonneg r)
  have u := le_mul_of_one_le_right pb.le pk
  have v := mul_le_mul_of_nonneg_left (show 2*a≤b*K by omega) pc.le
  apply le_of_mul_le_mul_left _ pb
  linarith only [h,j,v]

open NormGrid EisensteinResidual QuadraticAlgebra ResidualTransfer CREstimate
variable {n k e D Y d : ℤ} {U : Vec ℤ} {T V : Eis}

theorem Row.skew_bound (w : Row n C D r Y d T V U) (h : Data n C D U)
    (f : Frame n k C D e) (hi : 2*C^3<D^3*T.norm) (hr : 4*C≤|r|)
    (eq : d=ell (T*V)) :
    (ell T*r)^2≤78400*C^2*T.norm := by
  have pc := h.cpos
  have nz : ell T≠0 := fun z => f.off_axis w (by rw [z];exact dvd_zero _)
  let K := |T.re| + |T.im|
  have np := abs_pos.mpr nz
  have kp : 1≤K := by
    have le : |ell T|≤K := abs_add_le _ _
    omega
  have norm₁ : T.norm≤K^2 := by
    rw [norm_formula]
    have q := neg_le_abs (T.re*T.im)
    rw [abs_mul] at q
    unfold K
    linarith only [q,sq_abs T.re,sq_abs T.im,mul_nonneg (abs_nonneg T.re) (abs_nonneg T.im)]
  have norm₂ : K^2≤4*T.norm := by
    rw [norm_formula]
    unfold K
    nlinarith [sq_abs T.re,sq_abs T.im,sq_nonneg (T.re-T.im),
      sq_nonneg (|T.re| - |T.im|)]
  have g := estimate_gap w h f.ratio.2 hr (by omega) norm₁ eq
  rw [mul_assoc 2 (D^3) T.norm] at g
  have l := angle_bound (r:=r) (by positivity) hi (show 1≤|ell T| by omega) kp pc g
  rw [←abs_mul] at l
  have v := pow_le_pow_left₀ (abs_nonneg _) l 2
  rw [sq_abs] at v
  have u := mul_le_mul_of_nonneg_left norm₂ (sq_nonneg C)
  linarith only [v,u]

#print axioms Row.skew_bound

end ThreeCubesResearch.CubicBalance
