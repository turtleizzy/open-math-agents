import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

/-! Sextic sections integral at three for the classes ±2 modulo nine.
See Dec29AGITwo.md for the degree cancellation and Pell application. -/

namespace ThreeCubesResearch.AGI.Two

set_option maxHeartbeats 2200000

def A (u b : ℤ) := 9*u+2*b
def C (u b : ℤ) := 9*u^2-3*u*b-b^2
def q (u b : ℤ) := A u b ^ 2 * b * C u b
def X (u b : ℤ) :=
  -648*u^6+243*u^5*b+891*u^4*b^2-216*u^3*b^3-351*u^2*b^4-90*u*b^5-7*b^6
def Y (u b : ℤ) := -(A u b*b)^3-X u b
def Z (u b : ℤ) :=
  A u b*b*(108*u^4-27*u^3*b+36*u^2*b^2+24*u*b^3+3*b^4)

theorem level (u b : ℤ) :
    X u b^3+Y u b^3+Z u b^3 = (A u b*b^2) * q u b^3 := by
  unfold Y Z q
  unfold X A C
  ring

theorem pair (u b : ℤ) :
    X u b+Y u b = -(A u b*b)^3 := by
  unfold Y
  ring

theorem residual (u b : ℤ) :
    9*C u b = A u b^2-7*A u b*b+b^2 := by
  unfold C A
  ring

theorem fourthRoot (u b : ℤ) : C u b ∣ (3*u)^4-(A u b*b^2)*b := by
  refine ⟨9*u^2+3*u*b+2*b^2, ?_⟩
  unfold A C
  ring

theorem squareRoot (u b : ℤ) : C u b ∣ (6*u-b)^2-5*b^2 := by
  refine ⟨4, ?_⟩
  unfold C
  ring

theorem exactCongruence (u b : ℤ) :
    A u b ∣ 6561*X u b - b^6 ∧
    b ∣ 6561*X u b + 8*A u b^6 := by
  constructor
  · refine ⟨-22964*b^5-191907*b^4*u-287874*b^3*u^2+586845*b^2*u^3+
        282123*b*u^4-472392*u^5, ?_⟩
    unfold A X
    ring
  · refine ⟨-45415*b^5-576666*b^4*u-2147391*b^3*u^2-484056*b^2*u^3+
        8995131*b*u^4+7263027*u^5, ?_⟩
    unfold A X
    ring

theorem coprimeResidual {u b : ℤ} (h : IsCoprime (A u b) b) :
    IsCoprime (A u b) (C u b) ∧ IsCoprime b (C u b) := by
  constructor
  · have h1 : IsCoprime (A u b) (b^2) := h.pow_right
    have h2 := h1.add_mul_left_right (A u b-7*b)
    rw [show b^2+A u b*(A u b-7*b)=9*C u b by rw [residual]; ring] at h2
    exact h2.of_mul_right_right
  · have h1 : IsCoprime b (A u b^2) := h.symm.pow_right
    have h2 := h1.add_mul_left_right (b-7*A u b)
    rw [show A u b^2+b*(b-7*A u b)=9*C u b by rw [residual]; ring] at h2
    exact h2.of_mul_right_right

theorem coprimeX {u b : ℤ} (h : IsCoprime (A u b) b) :
    IsCoprime (A u b) (X u b) := by
  obtain ⟨k,hk⟩ := (exactCongruence u b).1
  have h1 : IsCoprime (A u b) (b^6) := h.pow_right
  have h2 := h1.add_mul_left_right k
  rw [← hk, add_sub_cancel] at h2
  exact h2.of_mul_right_right

theorem oddCoprimeX {u b : ℤ} (h : IsCoprime (A u b) b) (h8 : IsCoprime b 8) :
    IsCoprime b (X u b) := by
  obtain ⟨k,hk⟩ := (exactCongruence u b).2
  have h1 : IsCoprime b (A u b^6) := h.symm.pow_right
  have h2 := (h8.mul_right h1).neg_right.add_mul_left_right k
  rw [← hk, add_comm (6561*X u b), neg_add_cancel_left] at h2
  exact h2.of_mul_right_right

theorem exactOdd {u b : ℤ} (h : IsCoprime (A u b) b) (h8 : IsCoprime b 8)
    (m : ℤ) (hx : q u b ∣ m*X u b) (hy : q u b ∣ m*Y u b) :
    q u b ∣ m := by
  obtain ⟨ha,hb⟩ := coprimeResidual h
  have h1 : IsCoprime (A u b^2*b) (C u b) :=
    ha.pow_left.mul_left hb
  have h2 : IsCoprime (A u b^2*b) (X u b) :=
    (coprimeX h).pow_left.mul_left (oddCoprimeX h h8)
  have h3 : IsCoprime (C u b) (X u b + Y u b) := by
    rw [pair]
    exact (ha.mul_left hb).symm.pow_right.neg_right
  unfold q at hx hy ⊢
  apply h1.mul_dvd
  · apply h2.dvd_of_dvd_mul_right
    exact dvd_trans (dvd_mul_right _ _) hx
  · apply h3.dvd_of_dvd_mul_right
    rw [mul_add]
    exact dvd_trans (dvd_mul_left _ _) (dvd_add hx hy)

theorem unitOne (u : ℤ) : IsCoprime (A u 1) 1 ∧ IsCoprime (1 : ℤ) 8 := by
  exact ⟨⟨0,1,by ring⟩,⟨1,0,by ring⟩⟩

theorem sectionDenominator (u m : ℤ) (hx : q u 1 ∣ m*X u 1) (hy : q u 1 ∣ m*Y u 1) :
    q u 1 ∣ m := exactOdd (unitOne u).1 (unitOne u).2 m hx hy

theorem primeToThree (u : ℤ) : IsCoprime (3 : ℤ) (q u 1) := by
  have h1 : IsCoprime (3 : ℤ) (A u 1) := by
    refine ⟨3*u+1,-1,?_⟩
    unfold A
    ring
  have h2 : IsCoprime (3 : ℤ) (C u 1) := by
    refine ⟨3*u^2-u,-1,?_⟩
    unfold C
    ring
  unfold q
  rw [mul_one]
  exact h1.pow_right.mul_right h2

theorem pellTransition (u b : ℤ) :
    C (5*u+b) (9*u+2*b)=C u b ∧
    A (5*u+b) (9*u+2*b)=7*A u b-b := by
  unfold C A
  constructor <;> ring

theorem pellIntegral (u b : ℤ) (hc : C u b = -1) :
    (-X u b)^3+(-Y u b)^3+(-Z u b)^3 = A u b^7*b^5 ∧
    -X u b+(-Y u b) = (A u b*b)^3 := by
  constructor
  · have h := level u b
    unfold q at h
    rw [hc] at h
    rw [show (-X u b)^3+(-Y u b)^3+(-Z u b)^3 =
      -(X u b^3+Y u b^3+Z u b^3) by ring, h]
    ring
  · unfold Y
    ring

#print axioms level
#print axioms pair
#print axioms residual
#print axioms fourthRoot
#print axioms squareRoot
#print axioms exactCongruence
#print axioms coprimeResidual
#print axioms coprimeX
#print axioms oddCoprimeX
#print axioms exactOdd
#print axioms sectionDenominator
#print axioms primeToThree
#print axioms pellTransition
#print axioms pellIntegral

end ThreeCubesResearch.AGI.Two

namespace ThreeCubesResearch.AGI.Two

theorem scaled (n s u : ℤ) (h : A u 1 = n*s^12) :
    X u 1^3 + Y u 1^3 + Z u 1^3 = n*(n^2*s^28*C u 1)^3 ∧
    n^2*s^28*C u 1 = s^4*q u 1 := by
  rw [level]
  unfold q
  rw [h]
  constructor <;> ring

theorem scaledExact {u n s : ℤ} (h : A u 1 = n*s^12)
    (m : ℤ) (hx : n^2*s^28*C u 1 ∣ m*X u 1) (hy : n^2*s^28*C u 1 ∣ m*Y u 1) :
    n^2*s^28*C u 1 ∣ m := by
  rw [(scaled n s u h).2] at hx hy ⊢
  have h1 := coprimeX (unitOne u).1
  rw [h,pow_succ] at h1
  have hs : IsCoprime (s^4) (X u 1) :=
    h1.of_mul_left_right.of_mul_left_right.pow_left
  obtain ⟨k,hk⟩ := hs.dvd_of_dvd_mul_right (dvd_trans (dvd_mul_right _ _) hx)
  rw [hk,mul_assoc] at hx hy
  rw [hk]
  by_cases hz : s^4=0
  · rw [hz,zero_mul,zero_mul]
  have cancel (z : ℤ) (ht : s^4*q u 1 ∣ s^4*z) : q u 1 ∣ z := by
    obtain ⟨t,ht⟩ := ht
    rw [mul_assoc] at ht
    exact ⟨t,mul_left_cancel₀ hz ht⟩
  exact mul_dvd_mul_left _ (sectionDenominator u k (cancel _ hx) (cancel _ hy))

#print axioms scaled
#print axioms scaledExact

end ThreeCubesResearch.AGI.Two
