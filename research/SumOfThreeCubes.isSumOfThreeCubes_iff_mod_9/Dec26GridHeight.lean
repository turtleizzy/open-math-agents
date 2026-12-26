import Dec26GridBox
import Dec26GridLift

/-! Explicit polynomial bounds on the twists and cube-root bounds on the
nine coordinates, uniformly for signed nonzero levels. -/
namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra

private theorem third_bound {n s z d m T : ℤ}
    (hs : 1 ≤ s) (hn : |n| ≤ s^3) (hm : 0 < m)
    (ht : 0 < T) (hlt : T^6 ≤ m) (hd : d^2 ≤ 4*m)
    (he : z^3 = n-d*m) :
    (s+|z|)*T^3 ≤ 3*s*m := by
  have sp : 0 < s := by omega
  have tm : T^3 ≤ m := (pow_le_pow_right₀ (show 1 ≤ T by omega)
    (by decide : 3 ≤ 6)).trans hlt
  have st : s*T^3 ≤ s*m := mul_le_mul_of_nonneg_left tm sp.le
  by_cases hsmall : z^2 ≤ 4*m
  · have hz : |z| * T^3 ≤ 2*m := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_abs,← pow_mul]
      calc
        _ ≤ 4*m*m := mul_le_mul hsmall hlt (by positivity) (by positivity)
        _ = _ := by ring
    have sm : m ≤ s*m := le_mul_of_one_le_left hm.le hs
    linarith only [st,hz,sm]
  have hd' : |d| ≤ |z| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    omega
  have z3 : |z|^3 ≤ s^3 + |z| * m := by
    rw [← abs_pow,he]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos hm]
    exact add_le_add hn (mul_le_mul_of_nonneg_right hd' hm.le)
  have hz : |z| ≤ 2*s := by
    by_contra! bad
    have zz := pow_le_pow_left₀ (show 0 ≤ 2*s by positivity) bad.le 3
    have zm := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) (abs_nonneg z)
    nlinarith only [z3,zz,zm,sq_abs z,
      congrArg (fun t : ℤ => |z| * t) (sq_abs z),show 0 < s^3 by positivity]
  calc
    _ ≤ (s+2*s)*m := by gcongr
    _ = _ := by ring

theorem numerator_box {n s z T : ℤ} {C : Eis} {A : Vec ℤ} {B : Vec Eis}
    (hs : 1 ≤ s) (hn : |n| ≤ s^3) (hc : C ≠ 0)
    (he : C.re^3+C.im^3+z^3=n) (ht : 0 < T) (hlt : T^6 ≤ C.norm)
    (hsmall : Small B s T)
    (ha : mul n (thetaSub z) (adj n (R n B)) = sc C.norm A) :
    Box A s (1944*s^5*T) := by
  have hm := EisensteinResidual.norm_pos hc
  have hd : (C.re+C.im)^2 ≤ 4*C.norm := by
    rw [norm_formula]
    nlinarith [sq_nonneg (C.re-C.im)]
  have hz := third_bound (z:=z) hs hn hm ht hlt hd
    (by rw [← he,pair_cube];ring)
  have hb := ((R_box hs hn ht hsmall).adjugate hs hn).shift hs hn z
  rw [ha] at hb
  apply hb.unscale hm
  calc
    _ = ((s+|z|)*T^3)*(648*s^4*T) := by ring
    _ ≤ (3*s*C.norm)*(648*s^4*T) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    _ = _ := by ring

def twistBound (n : ℤ) : ℤ := 2239488 * n^2

theorem twist_bound {n s T : ℤ} {C q : Eis} {B : Vec Eis}
    (hs : 1 ≤ s) (hn : |n| ≤ s^3) (hu : s^3 ≤ 8*|n|) (hc : C ≠ 0)
    (ht : 0 < T) (hlt : T^6 ≤ C.norm) (hsmall : Small B s T)
    (he : N (n:Eis) B = q*C) : q.norm ≤ twistBound n := by
  have hm := EisensteinResidual.norm_pos hc
  apply le_of_mul_le_mul_right _ hm
  calc
    _ = N n (R n B) := by rw [norm_R,he,map_mul]
    _ ≤ |N n (R n B)| := le_abs_self _
    _ ≤ 6*(18*s^2*T^2)^3 := (R_box hs hn ht hsmall).bound hs hn
    _ = 34992*(s^3)^2*T^6 := by ring
    _ ≤ 34992*(8*|n|)^2*C.norm := by gcongr
    _ = _ := by rw [twistBound,mul_pow,sq_abs];ring

#print axioms numerator_box
#print axioms twist_bound
end ThreeCubesResearch.NormGrid
