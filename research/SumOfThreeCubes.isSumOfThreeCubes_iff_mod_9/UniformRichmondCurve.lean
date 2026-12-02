import UniformFirstPath
import Mathlib.Tactic.FieldSimp

/-! The generalized Richmond path and its normalization to the fixed
unit-surface model used by the finite geometric certificates. -/
namespace ThreeCubesResearch.UniformRichmond
open CubicPath UniformFiberBezout UniformFirstPath

def curve {R : Type*} [CommRing R] (d k s t : R) : Point R :=
  let z := k*t^3
  let H := s^6-z*s^3+z^2
  ![(s^3+z)*H,3*z*s^6-s^9-z^3,3*z*s^3*(s^3-z),d*t*s^2*H]

theorem on_curve {R : Type*} [CommRing R] {n d k : R} (h : n*d^3=9*k) (s t : R) :
    On n (curve d k s t) := by
  simp only [On,curve,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one,Matrix.cons_val_two,Matrix.head_cons]
  change ((s^3+k*t^3)*(s^6-k*t^3*s^3+(k*t^3)^2))^3+
    (3*(k*t^3)*s^6-s^9-(k*t^3)^3)^3+(3*(k*t^3)*s^3*(s^3-k*t^3))^3=
    n*(d*t*s^2*(s^6-k*t^3*s^3+(k*t^3)^2))^3
  linear_combination -(t^3*s^6*(s^6-k*t^3*s^3+(k*t^3)^2)^3)*h

theorem on_permute {R : Type*} [CommRing R] {n : R} {P : Point R} (o : Bool) (h : On n P) :
    On n (rho o P) := by
  cases o <;> simp [On,rho] at * <;> linear_combination h

theorem map_curve {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d k s t : R) :
    f ∘ curve d k s t=curve (f d) (f k) (f s) (f t) := by
  funext i; fin_cases i <;> simp [curve,Function.comp_def,map_ofNat]

theorem at_zero {R : Type*} [CommRing R] (d k s : R) :
    curve d k s 0= ![s^9,-s^9,0,0] := by
  funext i; fin_cases i <;> simp [curve] <;> ring

theorem normalized {K : Type*} [Field K] [CharZero K] {r d k s t y : K}
    (hk : r^3*d^3=9*k) (hy : r*d*t=3*s*y) :
    twist r (curve d k s t)=scale (s^9) (rvec y) := by
  have zz : k*t^3=3*s^3*y^3 := by
    apply mul_left_cancel₀ (by norm_num : (9:K)≠0)
    linear_combination -t^3*hk+((r*d*t)^2+(r*d*t)*(3*s*y)+(3*s*y)^2)*hy
  funext i
  fin_cases i
  all_goals simp [curve,twist,scale,rvec,zz]
  all_goals first | (solve | ring) | linear_combination s^2*(s^6-(3*s^3*y^3)*s^3+(3*s^3*y^3)^2)*hy

theorem normalized_div {K : Type*} [Field K] [CharZero K] {r d k s : K} (hs : s≠0)
    (hk : r^3*d^3=9*k) (t : K) :
    twist r (curve d k s t)=scale (s^9) (rvec (r*d*t/(3*s))) :=
  normalized hk (by field_simp)

#print axioms normalized_div
#print axioms on_curve
end ThreeCubesResearch.UniformRichmond
