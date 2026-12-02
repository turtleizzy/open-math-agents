module

public import RadialThirdDivisor
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.RadialThirdPrimeProgression

private theorem small_multiple {p v : ℤ} (hp : 0<p) (lo : -p<v) (hi : v<p)
    (hd : p ∣ v) : v=0 := by
  obtain ⟨k,rfl⟩ := hd
  rcases lt_trichotomy k 0 with hk|hk|hk
  · have h : 0 ≤ -1-k := by omega
    nlinarith [mul_nonneg hp.le h]
  · simp [hk]
  · have h : 0 ≤ k-1 := by omega
    nlinarith [mul_nonneg hp.le h]

/-- All candidate divisors on a sufficiently large prime target. -/
public theorem candidates (p d S W z : ℤ) (hp : Prime p) (hL : 100<p)
    (hd : d^2 ∣ 4*p^3) (hne : S*W^2≠0)
    (hs : S*W^2=p-d) (hz : S^3+4*z^3=p+3*d) :
    d=1 ∨ d= -1 ∨ d=2 ∨ d= -2 := by
  have hpos : 0<p := by omega
  have hpd : ¬ p ∣ d := by
    rintro ⟨e,he⟩
    obtain ⟨u,hu⟩ := hd
    rw [he] at hu hs hz
    have small : e^2 ∣ 4*p := by
      refine ⟨u,?_⟩
      apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
      linear_combination hu
    have eb := Int.le_of_dvd (by positivity : 0<4*p) small
    have loe : -p<1-e := by nlinarith [sq_nonneg (e+8),sq_nonneg (e-8)]
    have hie : 1-e<p := by nlinarith [sq_nonneg (e+8),sq_nonneg (e-8)]
    have loi : -p<1+3*e := by nlinarith [sq_nonneg (e+8),sq_nonneg (e-8)]
    have hii : 1+3*e<p := by nlinarith [sq_nonneg (e+8),sq_nonneg (e-8)]
    have hw : ¬ p ∣ W := by
      rintro ⟨v,hv⟩
      have dvd : p ∣ 1-e := by
        refine ⟨S*v^2,?_⟩
        apply mul_left_cancel₀ hp.ne_zero
        rw [hv] at hs
        linear_combination -hs
      have zero := small_multiple hpos loe hie dvd
      have : e=1 := by omega
      simp only [this,mul_one,sub_self] at hs
      exact hne hs
    have ds : p ∣ S*W^2 := ⟨1-e,by linear_combination hs⟩
    obtain ⟨v,hv⟩ := (hp.dvd_mul.mp ds).resolve_right (fun h => hw (hp.dvd_of_dvd_pow h))
    have dz : p ∣ 4*z^3 := ⟨1+3*e-p^2*v^3,by rw [hv] at hz; linear_combination hz⟩
    have nf : ¬p ∣ 4 := fun h => by
      have := Int.le_of_dvd (by decide : (0:ℤ)<4) h
      omega
    obtain ⟨w,ew⟩ := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp dz).resolve_left nf)
    have dvd : p ∣ 1+3*e := by
      refine ⟨p*(v^3+4*w^3),?_⟩
      apply mul_left_cancel₀ hp.ne_zero
      rw [hv,ew] at hz
      linear_combination -hz
    have := small_multiple hpos loi hii dvd
    omega
  have cp : IsCoprime (d^2) (p^3) := (hp.coprime_iff_not_dvd.mpr hpd).symm.pow_left.pow_right
  have least := Int.le_of_dvd (by decide : (0:ℤ)<4) (cp.dvd_of_dvd_mul_right hd)
  have nz : d≠0 := by
    intro h
    subst d
    simp [hp.ne_zero] at hd
  have lo : -2≤d := by nlinarith [sq_nonneg (d+2)]
  have hi : d≤2 := by nlinarith [sq_nonneg (d-2)]
  omega

/-- A prime in this reduced progression cannot satisfy the necessary
integral radial-division equations, independent of the source or its prime. -/
public theorem no_integral_data (k p d S W z : ℤ)
    (hp : Prime p) (hL : 100<p) (pc : p=5378773663+36832902561*k)
    (hd : d^2 ∣ 4*p^3) (hne : S*W^2≠0)
    (hs : S*W^2=p-d) (hz : S^3+4*z^3=p+3*d) : False := by
  have hc := candidates p d S W z hp hL hd hne hs hz
  exact RadialThirdDivisor.progression_obstruction k S z d hc (pc ▸ hz)

end ThreeCubesResearch.RadialThirdPrimeProgression
#print axioms ThreeCubesResearch.RadialThirdPrimeProgression.candidates
#print axioms ThreeCubesResearch.RadialThirdPrimeProgression.no_integral_data
