import Dec29BallNormUnit
import Mathlib.Algebra.Prime.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision

/-! A product of three pair sums in the ring with the cube of the linear relation. -/
namespace ThreeCubesResearch.BallNorm

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R]

def Usable (P : R[X]) : Prop := P≠0 ∧ ¬ IsUnit (P.coeff 0)

theorem singular_product {P Q R₁ : R[X]}
    (hp : Usable P) (hq : Usable Q) (hr : Usable R₁)
    (hd : P.natDegree ≤ 2)
    (h : IsUnit (P.coeff 0+Q.coeff 0+R₁.coeff 0))
    (hz : P.coeff 0=0)
    (hc : X^3 ∣ P*Q*R₁) : False := by
  rw [hz,zero_add] at h
  have hn : ¬X ∣ Q := by
    intro he
    rw [X_dvd_iff.mp he,zero_add] at h
    exact hr.2 h
  have hm : ¬X ∣ R₁ := by
    intro he
    rw [X_dvd_iff.mp he,add_zero] at h
    exact hq.2 h
  have hP := prime_X.pow_dvd_of_dvd_mul_right 3 hn
    (prime_X.pow_dvd_of_dvd_mul_right 3 hm hc)
  have hi := natDegree_le_of_dvd hP hp.1
  rw [natDegree_X_pow] at hi
  omega

theorem avoid_constant {P Q R₁ : R[X]} {a : R}
    (hp : Usable P) (hq : Usable Q) (hr : Usable R₁)
    (dp : P.natDegree ≤ 2) (dq : Q.natDegree ≤ 2) (dr : R₁.natDegree ≤ 2)
    (h : IsUnit (P.coeff 0+Q.coeff 0+R₁.coeff 0))
    (ha : a=0 ∨ IsUnit a)
    (hc : X^3 ∣ P*Q*R₁-C a) : False := by
  have he := X_pow_dvd_iff.mp hc 0 (by decide)
  simp only [coeff_sub,mul_coeff_zero,coeff_C_zero,sub_eq_zero] at he
  have h0 : a=0 := by
    rcases ha with ha|ha
    · exact ha
    rw [← he] at ha
    exact (hp.2 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left ha))).elim
  rw [h0,map_zero,sub_zero] at hc
  rw [h0] at he
  rcases mul_eq_zero.mp he with hpq|hx
  · rcases mul_eq_zero.mp hpq with hx|hx
    · exact singular_product hp hq hr dp h hx hc
    · exact singular_product hq hp hr dq (by rw [add_comm _ (P.coeff 0)]; exact h)
        hx (by rw [mul_comm Q P]; exact hc)
  · exact singular_product hr hp hq dr (by convert h using 1; ring)
      hx (by convert hc using 1; ring)

#print axioms singular_product
#print axioms avoid_constant

end ThreeCubesResearch.BallNorm
