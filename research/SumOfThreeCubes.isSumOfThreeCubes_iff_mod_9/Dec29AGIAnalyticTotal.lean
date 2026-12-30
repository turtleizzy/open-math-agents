import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Algebra and the wild exponent exclusion in Dec29AGIAnalyticTotal.md.
The disc argument and the application to rational triples are on paper. -/

namespace ThreeCubesResearch.AGI.AnalyticTotal

open Polynomial

set_option maxHeartbeats 1200000

theorem expansion (k a h : ℚ) :
    ((k+3*a+h)^3-(k+3*a)^3)/3 =
    (k+3*a)^2*h + (k+3*a)*h^2 + h^3/3 := by ring

theorem moments (W R D : ℚ) :
    let a := (W-R+D)/2
    let b := (W-R-D)/2
    a+b+R=W ∧ a-b=D ∧
    a^2+b^2+R^2 = 3*R^2/2-R*W+W^2/2+D^2/2 ∧
    (a^3+b^3+R^3)/3= R^3/4+W^3/12+(R^2*W-R*W^2)/4+(W-R)*D^2/4 := by
  dsimp
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem mark (k a b c m n p : ℚ) (hs : m+n+p=3) (hk : k^3=k) :
    let d := m*a+n*b+p*c
    (m*(k+3*a)^3+n*(k+3*b)^3+p*(k+3*c)^3)/3 =
    k+3*k^2*d+9*(k*(m*a^2+n*b^2+p*c^2)+m*a^3+n*b^3+p*c^3) := by
  dsimp
  linear_combination (k^3/3)*hs + hk

theorem shifted (x y z m n p q : ℚ) (hs : m+n+p=3) :
    (m*(q+x)^3+n*(q+y)^3+p*(q+z)^3)/3-q^3-q^2*(m*x+n*y+p*z)
      = q*(m*x^2+n*y^2+p*z^2)+(m*x^3+n*y^3+p*z^3)/3 := by
  linear_combination (q^3/3)*hs

theorem nodeValue (q t : ℚ) :
    q*(3*(t/3)^2)+3*(t/3)^3/3 + q^3 + q^2*t = (q+t/3)^3 := by ring

theorem splitNode (a b c u v s : ℚ) (hs : s^2=b^2-4*a*c) :
    4*a*(a*u^2+b*u*v+c*v^2) =
       (2*a*u+(b+s)*v)*(2*a*u+(b-s)*v) := by
  linear_combination v^2*hs

theorem normalizeNode {K : Type*} [Field K] (r d k : K) (hr : r ≠ 0)
    (h : 2*r^3+k*(r^2+d^2)=0) :
    2*r+k*(1+(d/r)^2)=0 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 hr)
  rw [zero_mul,add_mul,mul_assoc k,add_mul,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hr)]
  linear_combination h

/-- Exponent classes of the three displacements in a critical face. -/
theorem sixth (a b i u z : ℤ) (hb : 0 < b) (hi : 0 ≤ i) (hib : i < b)
    (ha : a*i*6=b*(6*u+1)) (hz : 6*i=b*z) :
    z=1 ∨ z=5 := by
  have he : a*z=6*u+1 := by
    apply mul_left_cancel₀ (show b ≠ 0 by omega)
    linear_combination ha-a*hz
  have hm : z < 6 := by
    apply (mul_lt_mul_iff_right₀ hb).mp
    rw [← hz]
    omega
  have hp : 0 ≤ z := by
    apply nonneg_of_mul_nonneg_right _ hb
    rw [← hz]
    omega
  interval_cases z <;> omega

section Wild

variable {k : Type*} [Field k]

/-- A rational function whose square minus a nonzero constant has
nonzero Euler eigenvalue must be constant. -/
theorem eulerSquare (P Q : k[X]) (j β : k) (hj : j ≠ 0) (hb : β ≠ 0)
    (hc : IsCoprime P Q)
    (h : 2*X*P*(derivative P*Q-P*derivative Q) =
         C j * (P^2-C β*Q^2)*Q) :
    P.natDegree = 0 ∧ Q.natDegree = 0 := by
  have he : C (j*β) * Q^3 =
      P*(C j*P*Q - 2*X*(derivative P*Q-P*derivative Q)) := by
    rw [map_mul]
    linear_combination h
  have hcop : IsCoprime P (Q^3) := by
    rw [pow_succ, pow_two]
    exact (hc.mul_right hc).mul_right hc
  have hunit : IsUnit (C (j*β) : k[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero hj hb))
  have hp : IsUnit P := by
    apply hcop.isUnit_of_dvd
    exact (hunit.dvd_mul_left).mp (he ▸ dvd_mul_right P _)
  have hdeg := natDegree_eq_zero_of_isUnit hp
  refine ⟨hdeg, ?_⟩
  by_contra hn
  have hder : derivative P=0 := by rw [eq_C_of_natDegree_eq_zero hdeg,derivative_C]
  rw [hder] at he
  simp only [zero_mul, zero_sub, mul_neg, sub_neg_eq_add] at he
  have hy := congrArg natDegree he
  rw [natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (mul_ne_zero hj hb)),natDegree_pow] at hy
  have hx : (2*X*(P*derivative Q)).natDegree ≤ Q.natDegree := by
    have h1 : (2*X : k[X]).natDegree ≤ 1 := by
      simpa using (natDegree_mul_le (p := (2 : k[X])) (q := X))
    have h2 : (P*derivative Q).natDegree ≤ P.natDegree + (derivative Q).natDegree := natDegree_mul_le
    have h3 := natDegree_derivative_lt hn
    refine natDegree_mul_le.trans ?_
    omega
  have hz : (C j*P*Q).natDegree ≤ Q.natDegree := by
    have hp1 := natDegree_mul_le (p := C j) (q := P)
    rw [natDegree_C,hdeg] at hp1
    exact natDegree_mul_le.trans (by omega)
  have hu : 3*Q.natDegree ≤ P.natDegree + Q.natDegree := by
    rw [hy]
    exact natDegree_mul_le.trans (Nat.add_le_add_left
      (natDegree_add_le _ _ |>.trans (max_le hz hx)) _)
  omega

theorem wild (P Q R U : k[X]) (j β : k) (hj : j ≠ 0) (hb : β ≠ 0)
    (hc : IsCoprime P Q) (hr : R ≠ 0) (hu : U ≠ 0) (hq : Q ≠ 0)
    (hdr : derivative R = 0) (hdu : X*derivative U = C j*U)
    (h : P^2*R = Q^2*(U+C β*R)) : False := by
  have hd := congrArg derivative h
  simp only [derivative_mul,derivative_sq,derivative_add,derivative_C,hdr,
    mul_zero,zero_mul,add_zero,map_ofNat] at hd
  have he : 2*X*P*(derivative P*Q-P*derivative Q) =
      C j * (P^2-C β*Q^2)*Q := by
    apply mul_right_cancel₀ hr
    linear_combination X*Q*hd - (2*X*derivative Q + C j*Q)*h + Q^3*hdu
  obtain ⟨hp,hq'⟩ := eulerSquare P Q j β hj hb hc he
  have hp0 : derivative P = 0 := by rw [eq_C_of_natDegree_eq_zero hp,derivative_C]
  have hq0 : derivative Q = 0 := by rw [eq_C_of_natDegree_eq_zero hq',derivative_C]
  have hU : C j * U * Q^3 = 0 := by
    linear_combination -Q^3*hdu - X*Q*hd +
      2*X*P*Q*R*hp0 - 2*X*Q^2*(U+C β*R)*hq0
  exact (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr hj) hu) (pow_ne_zero _ hq)) hU

/-- Clearing denominators in y² = X^j f³ + β gives this equation. -/
theorem shiftedCusp (P Q A B : k[X]) (j : ℕ) (β : k) (hj : (j : k) ≠ 0) (hb : β ≠ 0)
    (h3 : (3 : k) = 0) (hc : IsCoprime P Q) (ha : A ≠ 0) (hb' : B ≠ 0) (hq : Q ≠ 0)
    (h : P^2*B^3 = Q^2*(X^j*A^3+C β*B^3)) : False := by
  apply wild P Q (B^3) (X^j*A^3) (j:k) β hj hb hc (pow_ne_zero _ hb')
    (mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ ha)) hq _ _ h
  · rw [derivative_pow]
    simp only [Nat.cast_ofNat, h3,map_zero,zero_mul]
  · have hj' : 1 ≤ j := by
      by_contra! h'
      have : j=0 := by omega
      simp [this] at hj
    have hA : derivative (A^3) = 0 := by
      rw [derivative_pow]
      simp only [Nat.cast_ofNat,h3,map_zero,zero_mul]
    rw [derivative_mul,hA,derivative_pow,derivative_X]
    calc
      _ = C (j:k) * (X^(j-1)*X*A^3) := by ring
      _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hj']

end Wild

#print axioms expansion
#print axioms moments
#print axioms mark
#print axioms shifted
#print axioms nodeValue
#print axioms splitNode
#print axioms normalizeNode
#print axioms sixth
#print axioms eulerSquare
#print axioms wild
#print axioms shiftedCusp

end ThreeCubesResearch.AGI.AnalyticTotal
