import Mathlib

/-! Prime multiplicities in the leading logarithmic derivative
for a polynomial representation of a square of a binary cubic. -/
namespace ThreeCubesResearch.ICN.Binary
open Polynomial

abbrev Poly := ℚ[X]

def Balance (p A B : Poly) (t : ℕ) (k : ℚ) : Prop :=
  3*p*((t:Poly)*A*derivative B-(t-1:Poly)*derivative A*B) -
    2*derivative p*A*B = C k*A^2

private theorem deriv (q A : Poly) (a : ℕ) :
    q*derivative (q^a*A) = q^a*((a:Poly)*derivative q*A+q*derivative A) := by
  cases a with
  | zero => simp
  | succ n =>
    rw [derivative_mul,derivative_pow,Nat.succ_sub_one,map_natCast,pow_succ]
    ring

private theorem reduce {p q A B : Poly} {a b l t : ℕ} {k : ℚ} (qn : q≠0)
    (rel : a=b+l) (h : Balance p (q^a*A) (q^b*B) t k) :
    3*p*(((a:Poly)-t*l)*derivative q*A*B+q*((t:Poly)*A*derivative B-(t-1:Poly)*derivative A*B)) -
    2*q*derivative p*A*B = C k*q^l*A^2*q := by
  unfold Balance at h
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero a qn) (pow_ne_zero b qn))
  have aux : (q^a)^2=q^a*q^b*q^l := by
    rw [sq,mul_assoc,← pow_add q b,←rel]
  have id : (a:Poly)=b+l := by rw [rel,Nat.cast_add]
  rw [mul_pow,aux] at h
  linear_combination q*h - 3*p*t*(q^a*A)*(deriv q B b) +
    3*p*(t-1)*(q^b*B)*(deriv q A a) +
    3*p*t*q^a*q^b*A*B*derivative q*id

private theorem no_scalar {q : Poly} (hq : Prime q) {v : ℚ} (hv : q ∣ C v) : v=0 := by
  by_contra h
  exact hq.not_isUnit (isUnit_of_dvd_unit hv (isUnit_C.mpr (isUnit_iff_ne_zero.mpr h)))

private theorem no_deriv {q : Poly} (hq : Prime q) : ¬q ∣ derivative q := by
  have h := hq.irreducible.natDegree_pos.ne'
  intro d
  exact (natDegree_derivative_lt h).not_ge (natDegree_le_of_dvd d (derivative_ne_zero.mpr h))

theorem order_balance {p q A B : Poly} {a b l t : ℕ} {k : ℚ}
    (hp : Prime p) (hq : Prime q) (nA : ¬q ∣ A) (nB : ¬q ∣ B)
    (rel : a=b+l) (pl : 0<l) (h : Balance p (q^a*A) (q^b*B) t k) :
    a=t*l := by
  have red := reduce hq.ne_zero rel h
  have elim {v : ℚ} (d : q ∣ C v*derivative q*A*B) : v=0 :=
    no_scalar hq <| (hq.dvd_mul.mp ((hq.dvd_mul.mp
      ((hq.dvd_mul.mp d).resolve_right nB)).resolve_right nA)).resolve_right (no_deriv hq)
  by_cases e : q ∣ p
  · obtain ⟨r,hr⟩ := e
    have nr : ¬q ∣ r := by
      have ru : IsUnit r := (hp.irreducible.isUnit_or_isUnit hr).resolve_left hq.not_isUnit
      exact fun d => hq.not_isUnit (isUnit_of_dvd_unit d ru)
    rw [hr,derivative_mul] at red
    obtain ⟨s,hs⟩ := dvd_pow_self q pl.ne'
    rw [hs] at red
    have bad : q ∣ (C (3*((a:ℚ)-t*l)-2)*derivative q*A*B)*r := by
      refine ⟨C k*s*A^2+2*derivative r*A*B -
        3*r*((t:Poly)*A*derivative B-(t-1:Poly)*derivative A*B),?_⟩
      apply mul_left_cancel₀ hq.ne_zero
      simp only [map_sub,map_mul,map_ofNat,map_natCast]
      linear_combination red
    have u := elim ((hq.dvd_mul.mp bad).resolve_right nr)
    have v : (3:ℤ)*((a:ℤ)-t*l)-2=0 := by exact_mod_cast u
    omega
  have good : q ∣ (C (3*((a:ℚ)-t*l))*derivative q*A*B)*p := by
    refine ⟨C k*q^l*A^2+2*derivative p*A*B -
      3*p*((t:Poly)*A*derivative B-(t-1:Poly)*derivative A*B),?_⟩
    simp only [map_sub,map_mul,map_ofNat,map_natCast]
    linear_combination red
  have u := elim ((hq.dvd_mul.mp good).resolve_right e)
  have eq : (a:ℚ)=t*l := by linarith
  exact_mod_cast eq

theorem Balance.dvd {p A B : Poly} {t : ℕ} {k : ℚ}
    (h : Balance p A B t k) (hp : Prime p) (an : A≠0) (bn : B≠0) :
    A^t ∣ A*B^t := by
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero t an)).mpr
  intro q hq
  have fa := FiniteMultiplicity.of_not_isUnit hq.not_isUnit an
  have fb := FiniteMultiplicity.of_not_isUnit hq.not_isUnit bn
  rw [emultiplicity_pow hq,emultiplicity_mul hq,emultiplicity_pow hq,
    fa.emultiplicity_eq_multiplicity,fb.emultiplicity_eq_multiplicity]
  suffices h : t*multiplicity q A ≤ multiplicity q A+t*multiplicity q B by exact_mod_cast h
  rcases le_or_gt (multiplicity q A) (multiplicity q B) with e|e
  · exact (Nat.mul_le_mul_left _ e).trans (Nat.le_add_left _ _)
  obtain ⟨a,ha,na⟩ := fa.exists_eq_pow_mul_and_not_dvd
  obtain ⟨b,hb,nb⟩ := fb.exists_eq_pow_mul_and_not_dvd
  obtain ⟨l,rel⟩ := Nat.exists_eq_add_of_le e.le
  have pl : 0<l := by omega
  have eq := order_balance hp hq na nb rel pl (t:=t) (k:=k) (by rwa [←ha,←hb])
  nlinarith

#print axioms order_balance
#print axioms Balance.dvd
end ThreeCubesResearch.ICN.Binary
