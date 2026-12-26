import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Denominator content bounds for multiplication, and algebra in the
index-three reduction to finitely many nonsingular plane cubics. -/
namespace ThreeCubesResearch.Dec26Endpoint63Growth

/-- Magnitudes of the cleared sum and difference suffice for this bound.
A common factor of D and S may remove at most its own size here. -/
theorem clearing {D S U W V e : ℕ}
    (hs : D ∣ e*S) (hw : D*U ∣ e*(W*V)) :
    D*U ∣ e*((Nat.gcd D S)*(Nat.gcd U W)*(Nat.gcd U V)) := by
  have h : D*U ∣ e*Nat.gcd (Nat.gcd D S*U) (W*V) := by
    rw [← Nat.gcd_mul_right,← Nat.gcd_mul_left,← Nat.gcd_mul_left]
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_left _ _)
      (by rw [←mul_assoc]; exact Nat.mul_dvd_mul_right hs U)) hw
  apply h.trans
  apply Nat.mul_dvd_mul_left
  rw [mul_assoc]
  exact (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
    (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_mul_right_dvd_mul_gcd _ _ _))

theorem common_square {S D z N : ℕ} (h : Nat.gcd S (z^3) ∣ N*D^3) :
    Nat.gcd S (z^3) ∣ N*(Nat.gcd S D)^3 := by
  apply (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) h).trans
  apply (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
  apply Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _)
  rw [pow_succ,pow_succ (Nat.gcd S D)]
  apply (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
  apply Nat.mul_dvd_mul _ (dvd_refl _)
  rw [pow_two,pow_two]
  exact Nat.gcd_mul_right_dvd_mul_gcd _ _ _

theorem sigma_bound {σ S z W N D : ℕ}
    (hz : σ ∣ z^3) (hw : σ ∣ S*(3*W^2))
    (h : Nat.gcd S (z^3) ∣ N*D^3) :
    σ ∣ N*(Nat.gcd S D)^3*(3*W^2) := by
  apply (Nat.dvd_gcd hz hw).trans
  apply (Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
  exact Nat.mul_dvd_mul (by rw [Nat.gcd_comm]; exact common_square h)
    (Nat.gcd_dvd_right _ _)

theorem two_content {S σ U V W A B : ℕ}
    (hw : S ∣ σ*W) (hs : Nat.gcd S σ ∣ A) (hv : Nat.gcd W V ∣ B) :
    Nat.gcd (S*U) (σ*V) ∣ A*B*U := by
  apply (Nat.gcd_mul_left_dvd_mul_gcd _ _ _).trans
  apply Nat.mul_dvd_mul _ (Nat.gcd_dvd_left _ _)
  have h := Nat.gcd_dvd_gcd_of_dvd_left (σ*V) hw
  rw [Nat.gcd_mul_left] at h
  have ha := Nat.dvd_gcd (Nat.gcd_dvd_left S (σ*V)) h
  exact ha.trans ((Nat.gcd_mul_right_dvd_mul_gcd _ _ _).trans
    (Nat.mul_dvd_mul hs ((Nat.gcd_dvd_right _ _).trans hv)))

theorem tripling_value {z J σ A B : ℚ}
    (ha : z^3=σ*A) (hb : J=σ*B) :
    (3*(-12*z)*((-12*z)^3+4*(432*J)))^3=
      (-62208)^3*σ^4*A*(B-A)^3 := by
  rw [show 3*(-12*z)*((-12*z)^3+4*(432*J))= -62208*z*(J-z^3) by ring,
    mul_pow,mul_pow,ha,hb]
  ring

theorem linear_reduction {S W z J σ A B l d : ℚ}
    (hw : W ≠ 0) (hj : J=3*S*W^2+4*z^3)
    (ha : z^3=σ*A) (hb : J=σ*B) (hl : z=l*W)
    (hd : 3*W^2*d=σ*(B-A)) :
    S=d-l^3*W := by
  apply mul_right_cancel₀ (show (3:ℚ)*W^2 ≠ 0 by positivity)
  rw [hl] at ha hj
  linear_combination -hj+hb-ha-hd

theorem resulting_cubic {S W z n D l d : ℚ} (hl : z=l*W)
    (hs : S=d-l^3*W) (hn : 4*n*D^3=S^3+3*S*W^2+4*z^3) :
    4*n*D^3=(d-l^3*W)^3+3*d*W^2+l^3*W^3 := by
  rw [hn,hl,hs]
  ring

def disc (a b c d : ℚ) : ℚ :=
  b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

theorem discrim (u d : ℚ) :
    disc (u-u^3) (3*d*(u^2+1)) (-3*d^2*u) (d^3) =
      -108*d^6*(4*u^2+1) := by
  unfold disc
  ring

theorem nonsingular (u d : ℚ) (hd : d ≠ 0) :
    disc (u-u^3) (3*d*(u^2+1)) (-3*d^2*u) (d^3) ≠ 0 := by
  rw [discrim]
  exact mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 6 hd))
    (ne_of_gt (by positivity))

end ThreeCubesResearch.Dec26Endpoint63Growth

#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.clearing
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.common_square
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.sigma_bound
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.two_content
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.tripling_value
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.linear_reduction
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.resulting_cubic
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.discrim
#print axioms ThreeCubesResearch.Dec26Endpoint63Growth.nonsingular
