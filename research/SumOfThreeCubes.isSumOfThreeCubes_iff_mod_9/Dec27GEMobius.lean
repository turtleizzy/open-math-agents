import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A polynomial lifting the cube root at an arbitrary Möbius cubic. -/

namespace ThreeCubesResearch.Dec27GE.Mobius

open Polynomial

variable {R : Type*} [CommRing R]

def B (a t n : R) := (1+a*t)^3 - n*t^3

def S (r t n : R) := 2*r^7 - 7*n*t^3*r^4 + 14*n^2*t^6*r

def G (a t n : R) :=
  2 - 4*a*t + 6*a^2*t^2 - (8*a^3+n)*t^3 + 5*a*(2*a^3+n)*t^4
    - 3*a^2*(4*a^3+5*n)*t^5 + (14*a^6+35*a^3*n+5*n^2)*t^6

/-- Numerator of the degree-eight residue. Divide by 9n². -/
def N (a t n : R) :=
  -2*a*(8*a^6+35*a^3*n+20*n^2)
  -18*a^2*(7*a^6+28*a^3*n+10*n^2)*t
  +2*(-217*a^9-798*a^6*n-210*a^3*n^2+10*n^3)*t^2
  +2*a*(-427*a^9-1428*a^6*n-210*a^3*n^2+40*n^3)*t^3
  +3*a^2*(-350*a^9-1029*a^6*n+84*a^3*n^2+80*n^3)*t^4
  -2*(413*a^12+994*a^9*n-546*a^6*n^2-140*a^3*n^3+8*n^4)*t^5
  -2*a*(n-a^3)*(-203*a^9-546*a^6*n+20*n^3)*t^6
  -6*a^2*(n-a^3)^2*(19*a^6+52*a^3*n+10*n^2)*t^7
  +(n-a^3)^3*(14*a^6+35*a^3*n+5*n^2)*t^8

theorem lift (r t n : R) :
    (r^3 - n*t^3)^3 ∣ S r t n ^ 3 - n*(9*n^2*t^7)^3 := by
  refine ⟨729*n^4*t^12 - 557*n^3*t^9*r^3 + 258*n^2*t^6*r^6
    - 60*n*t^3*r^9 + 8*r^12, ?_⟩
  unfold S
  ring

set_option maxHeartbeats 1000000 in
theorem truncate (a t n : R) :
    S (1+a*t) t n = t^7 * N a t n + G a t n * B a t n ^ 3 := by
  unfold B S G N
  ring

theorem coprime (a t n : R) : IsCoprime (B a t n) t := by
  refine ⟨1, -(3*a+3*a^2*t+(a^3-n)*t^2), ?_⟩
  unfold B
  ring

theorem clear {b s f z g n : R} (h : b^3 ∣ s^3 - n*f^3)
    (hs : s = f*z + g*b^3) (hp : IsCoprime b f) :
    b^3 ∣ z^3-n := by
  apply (hp.pow (m := 3) (n := 3)).dvd_of_dvd_mul_left
  obtain ⟨q, hq⟩ := h
  rw [hs] at hq
  refine ⟨q - 3*f^2*z^2*g - 3*f*z*g^2*b^3 - g^3*b^6, ?_⟩
  linear_combination hq

theorem lift_mobius (a t n u : R) (hu : u*(9*n^2) = 1) :
    B a t n ^ 3 ∣ (u*N a t n)^3 - n := by
  have hc : IsCoprime (B a t n) (9*n^2) := ⟨0,u, by rw [zero_mul, zero_add, hu]⟩
  refine clear (b := B a t n) (s := S (1+a*t) t n) (f := 9*n^2*t^7)
    (g := G a t n) (lift (1+a*t) t n) ?_ (hc.mul_right (coprime a t n).pow_right)
  rw [truncate]
  linear_combination -t^7*N a t n*hu

theorem critical (b z : R[X]) (n : R) (u v : R[X])
    (hu : u*C (3:R) = 1) (hv : v*C n = 1)
    (h : b^3 ∣ z^3 - C n) : b^2 ∣ derivative z := by
  have h' := pow_sub_one_dvd_derivative_of_pow_dvd h
  rw [derivative_sub, derivative_pow, derivative_C, sub_zero, Nat.cast_ofNat] at h'
  obtain ⟨q, hq⟩ := h
  have hp : IsCoprime b z := by
    refine ⟨-v*b^2*q, v*z^2, ?_⟩
    linear_combination v*hq + hv
  have h3 : IsCoprime b (C (3:R)) := ⟨0, u, by rw [zero_mul, zero_add, hu]⟩
  exact (h3.pow_left.mul_right hp.pow).dvd_of_dvd_mul_left h'

theorem row {z n b f c k : R} (h : z^3-n = b^3*f)
    (hk : 3*c*k = -4*f - c^3) :
    4*n = 4*z^3 + (c*b)^3 + 3*(c*b)*b^2*k := by
  linear_combination -4*h - b^3*hk

#print axioms lift
#print axioms truncate
#print axioms coprime
#print axioms clear
#print axioms lift_mobius
#print axioms critical
#print axioms row

end ThreeCubesResearch.Dec27GE.Mobius
