
import SymmetricPellThird
import Mathlib.Tactic

namespace ThreeCubesResearch.PellIntegralTotalFibers
open SymmetricPellThird

/-- The fixed-sum projection of the earlier Pell curve is integral after
dividing the target by a cube. -/
def total (a d n t : ℤ) : ℤ :=
  n*d^2*(1+12*a*(a^2-1)*(a^3+1)*t^2)

theorem sum_coordinates {a d n l t : ℤ} (seed : level a=n*d^3) :
    left a l t+right a l t+denom a t*third a t =
      denom a t*d*total a d n t := by
  simp only [left,right,denom,third,scale,total]
  linear_combination 6*a^2*t*(1+12*a*(a^2-1)*(a^3+1)*t^2)*seed

private theorem congruent_units {a M : ℤ} (ap : 1<a) (mp : 0<M) (B : ℤ) :
    ∃ l t : ℤ, 0<t ∧ B<t ∧ l^2-disc a*t^2=1 ∧ M∣t := by
  let h := M*(|B|+1)
  have hp : 0<h := by dsimp [h];positivity
  have hB : B<h := by
    have := mul_le_mul_of_nonneg_right (show 1≤M by omega) (show 0≤|B|+1 by positivity)
    dsimp [h];linarith [le_abs_self B]
  have ap6 : 1≤a^6 := one_le_pow₀ (by omega)
  have dp : 0<disc a := by unfold disc;omega
  have ab : a^2≠(1:ℤ)^2 := by nlinarith [mul_pos (by omega : 0<a-1) (by omega : 0<a+1)]
  have ns : ¬IsSquare (disc a*h^2) := by
    simpa [disc] using nonsquare (by omega : a≠0) (by decide : (1:ℤ)≠0) hp.ne' ab
  obtain ⟨u,_,uy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare (mul_pos dp (sq_pos_of_pos hp)) ns
  have eq := u.prop
  have tB := mul_le_mul_of_nonneg_left (show 1≤u.y by omega) hp.le
  refine ⟨u.x,h*u.y,mul_pos hp uy,by linarith,by linear_combination eq,?_⟩
  exact ⟨(|B|+1)*u.y,by dsimp [h];ring⟩

/-- Arbitrarily large integer sums, with a rational mark having a
nonintegral coordinate and with the third coordinate integral. -/
theorem unbounded_totals {a d n : ℤ} (ap : 1<a) (dp : 0<d)
    (seed : level a=n*d^3) (B : ℤ) (M : ℤ) (mp : 0<M) :
    ∃ S z : ℤ, B<S ∧ M∣S-n*d^2 ∧ ∃ x y : ℚ, x+y+z=S ∧ x^3+y^3+(z:ℚ)^3=n ∧
      ¬∃ u v : ℤ, x=u ∧ y=v := by
  have apos : 0<a := by omega
  have lev : 0<level a := by unfold level; positivity
  have np : 0<n := pos_of_mul_pos_left (seed ▸ lev) (by positivity : 0≤d^3)
  have pos : 0<12*a*(a^2-1)*(a^3+1) := by
    have : 0<a^2-1 := by nlinarith [mul_pos (by omega : 0<a-1) (by omega : 0<a+1)]
    positivity
  obtain ⟨l,t,tp,bt,unit,mt⟩ := congruent_units ap mp (max B (2*a^3))
  let z := n*d^2*(1+3*scale a*t^2)
  let D := denom a t*d
  have dz : third a t=d*z := by unfold third z;rw [seed];ring
  have dn : D≠0 := by dsimp [D,denom];positivity
  have dq : (D:ℚ)≠0 := by exact_mod_cast dn
  have t2 : t≤t^2 := by nlinarith [mul_nonneg tp.le (show 0≤t-1 by omega)]
  have nd : 0<n*d^2 := by positivity
  have hi : B < total a d n t := by
    have h := mul_le_mul_of_nonneg_right (by omega : 1≤12*a*(a^2-1)*(a^3+1)) (sq_nonneg t)
    have z0 : 0≤1+12*a*(a^2-1)*(a^3+1)*t^2 := by positivity
    have k := mul_le_mul_of_nonneg_right (by omega : 1≤n*d^2) z0
    unfold total
    linarith [le_max_left B (2*a^3)]
  refine ⟨total a d n t,z,hi,?_,(left a l t:ℚ)/D,(right a l t:ℚ)/D,?_,?_,?_⟩
  · obtain ⟨k,hk⟩ := mt
    refine ⟨n*d^2*(12*a*(a^2-1)*(a^3+1))*k*t,?_⟩
    unfold total;rw [hk];ring
  · have h := sum_coordinates (l:=l) (t:=t) seed
    rw [dz] at h
    field_simp
    exact_mod_cast (show left a l t+right a l t+D*z=D*total a d n t by
      dsimp [D];linear_combination h)
  · have e := identity unit
    rw [seed,dz] at e
    field_simp
    exact_mod_cast (show (left a l t)^3+(right a l t)^3+D^3*z^3=D^3*n by
      dsimp [D];linear_combination e)
  · rintro ⟨u,v,hu,hv⟩
    have e1 : left a l t=denom a t*d*u := by
      change left a l t=D*u
      exact_mod_cast ((div_eq_iff dq).1 hu).trans (mul_comm _ _)
    have e2 : right a l t=denom a t*d*v := by
      change right a l t=D*v
      exact_mod_cast ((div_eq_iff dq).1 hv).trans (mul_comm _ _)
    have hle := Int.le_of_dvd (show 0<2*a^3 by positivity) (integral_divisor unit e1 e2)
    omega

end ThreeCubesResearch.PellIntegralTotalFibers
