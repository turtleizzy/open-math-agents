import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination

/-! Arithmetic of the two contacts on the plane reduction.
The passage to an intersection divisor is in Dec29AGIEndpoint.md. -/
namespace ThreeCubesResearch.AGI.Endpoint

theorem distinct_sum {K : Type*} [Field K] {x y z : K}
    (h : x^3+y^3+z^3 = 0) (hm : ¬ (x=0 ∧ y=0 ∧ z=0))
    (hxy : x+y = 0) : y+z ≠ 0 := by
  intro hyz
  have hy : y^3 = 0 := by
    linear_combination -h+(x^2-x*y+y^2)*hxy+(y^2-y*z+z^2)*hyz
  have he : y = 0 := by simpa using hy
  exact hm ⟨by simpa [he] using hxy, he, by simpa [he] using hyz⟩

/-- Heights at a break of the Gauss valuation. -/
theorem break_congruence {e s r i t : ℤ}
    (he : ¬3 ∣ e) (hh : e*s = 3*(i*s+t*r)) : 3 ∣ s := by
  have hp : Prime (3:ℤ) := by norm_num; decide
  exact (hp.dvd_or_dvd (show (3:ℤ) ∣ e*s from ⟨_,hh⟩)).resolve_left he

/-- Contact orders of the plane reduction are prime to three.
Here r/s is the reduced slope value and ±i an extreme exponent. -/
theorem contact_prime {e s r d i v : ℤ}
    (hs : 0 < s) (he : ¬3 ∣ e)
    (h : e*s = 3*(v*s+i*r)) (hd : s*d = 3*i) : ¬3 ∣ d := by
  have h1 : e = 3*v+d*r := by
    apply mul_right_cancel₀ (show s ≠ 0 by omega)
    linear_combination h - r * hd
  rintro ⟨q,hq⟩
  exact he ⟨v+q*r,by rw [h1,hq]; ring⟩

/-- Clearing a weight denominator of the Laurent polynomial.
The integer M is the pole order on one side of the reduced break. -/
theorem weight_nine {s M d : ℕ} (hM : 3 ∣ M) (hd : ¬3 ∣ d)
    (h : s*d = 3*M) : 9 ∣ s := by
  have hp : Nat.Prime 3 := by decide
  obtain ⟨c,hc⟩ := (hp.dvd_mul.mp (show 3 ∣ s*d from ⟨_,h⟩)).resolve_right hd
  rw [hc,mul_assoc] at h
  have hcd : c*d = M := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h
  rw [← hcd] at hM
  obtain ⟨q,hq⟩ := (hp.dvd_mul.mp hM).resolve_right hd
  exact ⟨q,by rw [hc,hq];ring⟩

theorem pole_lower {s M d : ℕ} (hs : 0 < s) (hs9 : 9 ∣ s)
    (h : s*d = 3*M) : 3*d ≤ M := by
  have he : 9*d ≤ 3*M := h ▸ Nat.mul_le_mul_right d (Nat.le_of_dvd hs hs9)
  omega

variable {G : Type*} [AddCommGroup G]

/-- Translate the midpoint by a flex. -/
theorem translate_midpoint {P Q T : G} {d e : ℕ}
    (hs : P+Q=T) (ht : 3 • T = 0)
    (h : d • P + e • Q = 0) (hk : 3 ∣ d+e) :
    (P+T)+(Q+T) = 0 ∧ d • (P+T) = e • (P+T) := by
  have ha : (P+T)+(Q+T) = 0 := by
    rw [add_add_add_comm,hs,← two_nsmul,← one_nsmul T,one_nsmul]
    simpa [three_nsmul,two_nsmul,add_assoc] using ht
  obtain ⟨k,hk⟩ := hk
  have hb : d • (P+T) + e • (Q+T) = 0 := by
    rw [smul_add,smul_add,add_add_add_comm,h,zero_add,← add_smul,hk,
      Nat.mul_comm,mul_smul,ht,smul_zero]
  have hq : Q+T = -(P+T) := eq_neg_of_add_eq_zero_left (by rw [add_comm,ha])
  rw [hq,smul_neg,← sub_eq_add_neg] at hb
  exact ⟨ha,sub_eq_zero.mp hb⟩

/-- d ≥ e after interchanging the contacts if needed. -/
theorem unequal_contacts {P Q T : G} {d e : ℕ}
    (hneq : P ≠ Q) (hs : P+Q=T) (ht : 3 • T = 0)
    (h : d • P + e • Q = 0) (hk : 3 ∣ d+e)
    (he : ¬3 ∣ e) (hd : e ≤ d) :
    4 ≤ d-e ∧ ¬3 ∣ d-e ∧ (d-e) • (P+T) = 0 ∧ (2:ℕ) • (P+T) ≠ 0 := by
  obtain ⟨ha,hb⟩ := translate_midpoint hs ht h hk
  have hc : (2:ℕ) • (P+T) ≠ 0 := by
    intro hx
    rw [two_nsmul] at hx
    exact hneq (add_right_cancel (add_left_cancel (hx.trans ha.symm)))
  have hsub : (d-e) • (P+T) = 0 := by
    rw [← Nat.sub_add_cancel hd,add_smul] at hb
    exact add_right_cancel (hb.trans (zero_add _).symm)
  have hp : ¬3 ∣ d-e := by omega
  refine ⟨?_,hp,hsub,hc⟩
  by_contra! hlt
  have hh : d-e = 1 ∨ d-e = 2 := by omega
  rcases hh with h1 | h2
  · rw [h1,one_nsmul] at hsub
    exact hc (by rw [hsub,smul_zero])
  · exact hc (h2 ▸ hsub)

theorem lower_bound {P Q T : G} {d e m : ℕ}
    (hneq : P ≠ Q) (hs : P+Q=T) (ht : 3 • T = 0)
    (h : d • P + e • Q = 0) (hk : 3 ∣ d+e)
    (he : ¬3 ∣ e) (hd : e ≤ d) (hm : 3*d ≤ m) :
    15 ≤ m ∧ (m ≤ 15 → d=5 ∧ e=1 ∧ (4:ℕ) • (P+T) = 0 ∧ (2:ℕ) • (P+T) ≠ 0) := by
  obtain ⟨ha,_,hc,h2⟩ := unequal_contacts hneq hs ht h hk he hd
  refine ⟨by omega,fun h15 => ⟨by omega,by omega,?_,h2⟩⟩
  rwa [show d-e = 4 by omega] at hc

#print axioms distinct_sum
#print axioms break_congruence
#print axioms contact_prime
#print axioms weight_nine
#print axioms pole_lower
#print axioms translate_midpoint
#print axioms unequal_contacts
#print axioms lower_bound

end ThreeCubesResearch.AGI.Endpoint
