import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Euler differentiation and removal of the first nonzero power. -/
namespace ThreeCubesResearch.FX.WildEuler
open Polynomial
variable {R : Type*} [CommRing R]

noncomputable def E (p : R[X]) : R[X] := X * derivative p

theorem E_add (p q : R[X]) : E (p+q) = E p+E q := by
  rw [E,E,E,derivative_add,mul_add]

theorem E_mul (p q : R[X]) : E (p*q) = E p*q+p*E q := by
  rw [E,E,E,derivative_mul]
  ring

theorem E_sq (p : R[X]) : E (p^2) = 2*p*E p := by
  rw [sq,E_mul]
  ring

theorem E_C (a : R) : E (C a) = 0 := by rw [E,derivative_C,mul_zero]

theorem E_num (n : ℕ) : E (n:R[X]) = 0 := by
  rw [←map_natCast (C:R →+* R[X]) n,E_C]

theorem E_two : E (2:R[X]) = 0 := by simpa using (E_num (R:=R) 2)

theorem E_one : E (1:R[X]) = 0 := by simpa using (E_num (R:=R) 1)

theorem E_pow (n : ℕ) : E (X^n:R[X]) = (n:R[X])*X^n := by
  cases n with
  | zero => simp [E_one]
  | succ n =>
    rw [E,derivative_X_pow,Nat.succ_sub_one,map_natCast,pow_succ]
    ring

theorem E_const (p : R[X]) : constantCoeff (E p) = 0 := by
  rw [E,map_mul]
  simp [constantCoeff_apply]

theorem const_X : constantCoeff (X:R[X]) = 0 := by simp [constantCoeff_apply]

theorem const_X_pos {n : ℕ} (h : 0 < n) : constantCoeff (X^n:R[X]) = 0 := by
  rw [map_pow,const_X,zero_pow h.ne']

variable [CharP R 3]

theorem E_cube (p : R[X]) : E (p^3) = 0 := by
  rw [E,derivative_pow,CharP.cast_eq_zero R 3,map_zero,zero_mul,zero_mul,mul_zero]

theorem two : (2:R)= -1 := by
  apply eq_neg_iff_add_eq_zero.mpr
  exact_mod_cast (show ((2+1:ℕ):R) = 0 from CharP.cast_eq_zero R 3)

theorem cast_unit {n : ℕ} (hn : ¬3 ∣ n) : IsUnit (n:R) := by
  have hm0 := congrArg (fun m : ℕ => (m:R)) (Nat.mod_add_div n 3)
  simp only [Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero R 3,zero_mul,add_zero] at hm0
  rw [←hm0]
  have hm : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h|h
  · simp [h]
  · rw [h]
    rw [Nat.cast_ofNat,two]
    exact isUnit_one.neg

variable [IsDomain R] [IsGCDMonoid R]

omit [CharP R 3] in
theorem peel {F g T : R[X]} {n : ℕ} (ne : constantCoeff F ≠ 0)
    (e : F*g = X^n*T) : ∃ W : R[X], g=X^n*W ∧ F*W=T := by
  have co : IsRelPrime X F := prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    (mt X_dvd_iff.mp ne)
  have div : X^n ∣ g := co.pow_left.dvd_of_dvd_mul_left ⟨T,e⟩
  obtain ⟨W,hw⟩ := div
  refine ⟨W,hw,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R:=R)))
  rw [hw] at e
  linear_combination e

omit [CharP R 3] in
theorem extract {F g T : R[X]} {n : ℕ} (ne : constantCoeff F ≠ 0)
    (e : F*g = X^n*T) : constantCoeff F ∣ constantCoeff T := by
  obtain ⟨W,_,hw⟩ := peel ne e
  exact ⟨constantCoeff W,by rw [←map_mul,hw]⟩

#print axioms E_cube
#print axioms peel
#print axioms extract
end ThreeCubesResearch.FX.WildEuler
