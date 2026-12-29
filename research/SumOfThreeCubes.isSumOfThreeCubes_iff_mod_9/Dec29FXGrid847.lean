import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.Int.Basic

/-!
An affine conic on the normalized grid at n=847.
The scaled polynomials are P/(D/154), -Q/D, R/(216*D).
The integer denominator obstruction uses x+z and x-z alone.
-/

namespace ThreeCubesResearch.FX.Grid.Sample

def D : ℤ := 4267904256

def P (a b : ℤ) : ℤ :=
  49*a^4-98*a^3*b-3234*a^2*b^2-645986*a*b^3+33854029*b^4

def Q (a b : ℤ) : ℤ :=
  343*a^4-8624*a^3*b-22638*a^2*b^2-11070752*a*b^3+520505095*b^4

def R (a b : ℤ) : ℤ :=
  2401*a^6-418803*a^4*b^2-39898936*a^3*b^3+1923290523*a^2*b^4+
    17604840792*a*b^5-203110373609*b^6

theorem equation (a b : ℤ) :
    4*216^2*((154*P a b)^3-847*(Q a b)^3) =
    216^2*D^3*b^12 + 3*D*(R a b)^2 := by
  unfold P Q R D
  ring

theorem denominator {a b v : ℤ} (hab : IsCoprime a b) (hb : 0 < b)
    (hv : R a b = -216*v*b^2*Q a b) : b = 1 := by
  have hp : Prime (7:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
  have hd : b ∣ 2401*a^6 := by
    refine ⟨-216*v*b*Q a b+418803*a^4*b+39898936*a^3*b^2-1923290523*a^2*b^3-
      17604840792*a*b^4+203110373609*b^5,?_⟩
    unfold R at hv
    linear_combination hv
  have h7 : ¬(7:ℤ) ∣ b := by
    rintro ⟨c,rfl⟩
    have ha6 : (7:ℤ) ∣ a^6 := by
      refine ⟨-216*v*c^2*(a^4-176*a^3*c-3234*a^2*c^2-11070752*a*c^3+
        3643535665*c^4)+1221*a^4*c^2+814264*a^3*c^3-274755789*a^2*c^4-
        17604840792*a*c^5+1421772615263*c^6,?_⟩
      apply mul_left_cancel₀ (show (2401:ℤ) ≠ 0 by decide)
      unfold R Q at hv
      linear_combination hv
    exact hp.not_isUnit (hab.isUnit_of_dvd' (hp.dvd_of_dvd_pow ha6) (dvd_mul_right 7 c))
  have h₁ : b ∣ (7:ℤ)^4 := hab.symm.pow_right.dvd_of_dvd_mul_right hd
  have hu : IsUnit b := (hp.coprime_iff_not_dvd.mpr h7).symm.pow_right.isUnit_of_dvd h₁
  rw [Int.isUnit_iff] at hu
  omega

theorem quartic_margin (a : ℤ) : 212000976 ≤ Q a 1 := by
  let s := a-29
  have hQ : Q a 1 = 7*(7*s^2+318*s)^2+79884*s^2+170100*(s-2)^2+212000976 := by
    unfold Q s
    ring
  rw [hQ]
  linarith [sq_nonneg (7*s^2+318*s),sq_nonneg s,sq_nonneg (s-2)]

theorem incompatible (a m : ℤ) (he : m*Q a 1=D) : False := by
  have hq := quartic_margin a
  have hp : 0 < Q a 1 := by omega
  unfold D at he
  have hm : 0 < m := by
    by_contra bad
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt bad) hp.le
    omega
  have hl : m < 21 := by
    by_contra bad
    have := mul_le_mul_of_nonneg_right (le_of_not_gt bad) hp.le
    omega
  have h5 : ∃ s : ℤ, Q a 1 = 7*s+5 := by
    refine ⟨49*a^4-1232*a^3-3234*a^2-1581536*a+74357870,?_⟩
    unfold Q
    ring
  obtain ⟨s,hs⟩ := h5
  rw [hs,mul_add] at he
  have he' : 7*(m*s)+5*m=4267904256 := by linear_combination he
  have hm' : ∃ t : ℤ, m=7*t := ⟨m/7,by omega⟩
  obtain ⟨t,rfl⟩ := hm'
  have h : 7*(t*s)+5*t=609700608 := by
    apply mul_left_cancel₀ (show (7:ℤ) ≠ 0 by decide)
    linear_combination he'
  omega

theorem no_integral_parameter {a b m v : ℤ} (hab : IsCoprime a b) (hb : 0 < b)
    (hv : R a b = -216*v*b^2*Q a b) (hm : m*Q a b = D*b^4) : False := by
  have h := denominator hab hb hv
  subst b
  exact incompatible a m (by simpa using hm)

#print axioms equation
#print axioms denominator
#print axioms quartic_margin
#print axioms incompatible
#print axioms no_integral_parameter

end ThreeCubesResearch.FX.Grid.Sample

namespace ThreeCubesResearch.FX.Grid.Sample

def localCheck (p t c : ℤ) : Prop :=
  c ∣ 216*D+R t 1 ∧ c ∣ 432*154*P t 1 ∧ c ∣ 216*D-R t 1 ∧
  c ∣ 432*Q t 1 ∧ ¬p*c ∣ 432*Q t 1

theorem two_three : localCheck 2 3 1024 ∧ localCheck 3 2 177147 := by
  unfold localCheck R D Q P
  decide

theorem another_point : (8:ℤ)^3 + (-2)^3 + 7^3 = 847 := by decide

#print axioms two_three
#print axioms another_point

end ThreeCubesResearch.FX.Grid.Sample
