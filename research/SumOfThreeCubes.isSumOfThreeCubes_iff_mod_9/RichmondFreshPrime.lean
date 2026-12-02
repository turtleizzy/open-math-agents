import RichmondTangentRamification
import Mathlib.Algebra.Polynomial.Taylor

/-! An explicit prime outside any finite divisor, and an integral
specialization where the first Richmond discriminant factor has valuation one. -/
namespace ThreeCubesResearch.RichmondFreshPrime
open Polynomial

def control (k u : ℤ) := 2*k^3+6*k^2*u^3-3*k*u^6+2*u^9
def slope (k u : ℤ) := 18*k^2*u^2-18*k*u^5+18*u^8

private def multiplier (w : ℤ) := 1+w*(24+w*(512*w-96))

private theorem explicit_factor (k m : ℤ) :
    control k (2*k*m) = (2*k^3)*multiplier (k^2*m^3) := by
  unfold control multiplier
  ring

theorem fresh_divisor (k : ℤ) (hk : k≠0) (m : ℕ) (hm : 0<m) :
    ∃p : ℕ, p.Prime ∧ ¬p∣m ∧ (p:ℤ)∣control k (2*k*m) := by
  let w : ℤ := k^2*(m:ℤ)^3
  have wp : 0<w := by dsimp [w]; positivity
  have wp' : 0<512*w-96 := by omega
  have mp : 1<multiplier w := by
    unfold multiplier
    have := mul_pos wp (add_pos (show (0:ℤ)<24 by decide) (mul_pos wp wp'))
    omega
  let p := (multiplier w).natAbs.minFac
  have big : 1 < (multiplier w).natAbs := by omega
  have pp : p.Prime := Nat.minFac_prime (by omega : (multiplier w).natAbs≠1)
  have pd : (p:ℤ)∣multiplier w := Int.natCast_dvd.mpr (Nat.minFac_dvd _)
  have md : (m:ℤ)∣w := ⟨k^2*(m:ℤ)^2,by dsimp [w]; ring⟩
  refine ⟨p,pp,?_,?_⟩
  · intro h
    have pw := (show (p:ℤ)∣m by exact_mod_cast h).trans md
    have pw' := dvd_mul_of_dvd_left pw (24+w*(512*w-96))
    have one : (p:ℤ)∣1 := by simpa only [multiplier,add_sub_cancel_right] using dvd_sub pd pw'
    exact pp.not_dvd_one (by exact_mod_cast one)
  · rw [explicit_factor]
    exact dvd_mul_of_dvd_right pd _

theorem simple_bezout (k u : ℤ) :
    18*(9*k^2-7*k*u^3+5*u^6)*control k u-u*(40*k^2-19*k*u^3+10*u^6)*slope k u=324*k^5 := by
  unfold control slope
  ring

/-- One of two adjacent lifts of a simple root has valuation exactly one. -/
theorem first_power (f : ℤ[X]) (p x : ℤ) (np : p≠0)
    (root : p∣f.eval x) (simple : ¬p∣f.derivative.eval x) :
    ∃ u : ℤ, (u=x ∨ u=x+p) ∧ p∣f.eval u ∧ ¬p^2∣f.eval u := by
  by_cases old : p^2∣f.eval x
  · obtain ⟨b,hb⟩ := old
    obtain ⟨c,eq⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add x p
    refine ⟨x+p,Or.inr rfl,⟨p*c+f.derivative.eval x+p*b,by linear_combination -eq+hb⟩,?_⟩
    rintro ⟨v,hv⟩
    apply simple
    refine ⟨v-c-b,?_⟩
    apply mul_left_cancel₀ np
    linear_combination eq-hb+hv
  · exact ⟨x,Or.inl rfl,root,old⟩

private noncomputable def poly (k : ℤ) : ℤ[X] :=
  C (2*k^3)+C (6*k^2)*X^3-C (3*k)*X^6+2*X^9

private theorem poly_value (k u : ℤ) : (poly k).eval u=control k u := by
  simp [poly,control]

private theorem derivative_value (k u : ℤ) : (poly k).derivative.eval u=slope k u := by
  simp [poly,slope,derivative_mul,derivative_pow]; ring

theorem exists_fresh_first_power (k : ℤ) (hk : k≠0) (m : ℕ) (hm : 0<m) :
    ∃p : ℕ, p.Prime ∧ ¬p∣m ∧ ∃u : ℤ, (p:ℤ)∣control k u ∧ ¬(p:ℤ)^2∣control k u := by
  let e : ℤ := 324*k^5
  have en : 0<e.natAbs := Int.natAbs_pos.mpr (mul_ne_zero (by decide) (pow_ne_zero 5 hk))
  obtain ⟨p,pp,avoid,hr⟩ := fresh_divisor k hk (e.natAbs*m) (Nat.mul_pos en hm)
  let u : ℤ := 2*k*(e.natAbs*m:ℕ)
  have root : (p:ℤ)∣control k u := by simpa [u] using hr
  have slope_unit : ¬(p:ℤ)∣slope k u := by
    intro hd
    have hd' := dvd_sub (dvd_mul_of_dvd_right root (18*(9*k^2-7*k*u^3+5*u^6)))
      (dvd_mul_of_dvd_right hd (u*(40*k^2-19*k*u^3+10*u^6)))
    rw [simple_bezout] at hd'
    exact avoid ((Int.natCast_dvd.mp hd').trans (dvd_mul_right e.natAbs m))
  obtain ⟨t,_,ht,ht'⟩ := first_power (poly k) p u (by exact_mod_cast pp.ne_zero)
    (by simpa [poly_value] using root) (by simpa [derivative_value] using slope_unit)
  exact ⟨p,pp,fun d => avoid (d.trans (dvd_mul_left m e.natAbs)),t,
    by simpa [poly_value] using ht,by simpa [poly_value] using ht'⟩

#print axioms fresh_divisor
#print axioms simple_bezout
#print axioms first_power
#print axioms exists_fresh_first_power
end ThreeCubesResearch.RichmondFreshPrime
