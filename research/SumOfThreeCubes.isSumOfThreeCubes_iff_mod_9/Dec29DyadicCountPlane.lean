import Dec29DyadicCountRow

/-! Divisibility and size of the polar form for a normalized displacement. -/
namespace ThreeCubesResearch.DyadicCount

open Stride
open QuadLift (Box)

variable {n D m H N : ℤ} {A X W : Vec}

theorem tangency (u : m≠0) (q : cube A=n*D^3) (z : m^2∣cube X-n)
    (r : A-D • X=m • W) : m∣3*polar W A := by
  have f : D • X=A-m • W := by rw [←r];abel
  have y : cube (A-m • W)-cube A=m*((-3)*polar W A+m*(3*polar A W-m*cube W)) := by
    simp [polar,cube];ring
  rw [←f,cube_scale,q,show D^3*cube X-n*D^3=D^3*(cube X-n) by ring] at y
  have v : m*m∣D^3*(cube X-n) := dvd_mul_of_dvd_right (by rwa [←sq]) _
  rw [y] at v
  have g := (dvd_add_left (dvd_mul_right m _)).mp ((mul_dvd_mul_iff_left u).mp v)
  rwa [neg_mul,dvd_neg] at g

theorem box_residual (v : 0< m) (k : 1≤ N) (u : 0< H)
    (g : Box H A) (d : |D|≤ H) (x : Box (m*N) X) (e : A-D • X=m • W) :
    Box (2*H*N) W := by
  intro i
  have t : A i-D*X i=m*W i := congrFun e i
  apply le_of_mul_le_mul_left _ v
  rw [← abs_of_pos v,←abs_mul,t.symm,abs_of_pos v]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have z : 1≤ m*N := one_le_mul_of_one_le_of_one_le (by omega) k
  refine (add_le_add ((g i).trans (le_mul_of_one_le_right u.le z))
    (mul_le_mul d (x i) (abs_nonneg _) u.le)).trans_eq ?_
  ring

theorem box_polar (g : Box H A) (v : Box (2*H*N) W) :
    |3*polar W A|≤18*H^3*N := by
  have w (i : Fin 3) : |W i*A i^2|≤2*H*N*H^2 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (v i) (pow_le_pow_left₀ (abs_nonneg _) (g i) _)
      (by positivity) ((abs_nonneg _).trans (v i))
  rw [abs_mul]
  have y : |polar W A|≤2*H*N*H^2+2*H*N*H^2+2*H*N*H^2 :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (w 0) (w 1))) (w 2))
  exact (mul_le_mul_of_nonneg_left y (abs_nonneg (3:ℤ))).trans_eq (by norm_num;ring)

#print axioms tangency
#print axioms box_residual
#print axioms box_polar

end ThreeCubesResearch.DyadicCount
