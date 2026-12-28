import Mathlib

/-! Denominator divisibility for an integral total. -/

namespace ThreeCubesResearch.IDTraceNorm

def F (x y z : ℤ) := x^3+y^3+z^3
def Q (x y z : ℤ) := x^2+y^2+z^2-x*y-y*z-z*x
def T (x y z : ℤ) := x*y+y*z+z*x

variable {x y z n S h B R : ℤ}

structure Source (x y z n S h : ℤ) : Prop where
  pos : 0 < h
  sum : x+y+z = h*S
  cubes : F x y z = n*h^3
  prim : ∀ p : ℤ, Prime p → p∣h → p∣x → p∣y → ¬p∣z

theorem Source.prod (s : Source x y z n S h) : h∣x*y*z := by
  have e : h^3*(n-S^3)=3*(x*y*z-h*S*T x y z) := by
    rw [mul_sub,mul_comm (h^3),←s.cubes,←mul_pow,←s.sum]
    unfold F T
    ring
  have t : (3:ℤ)∣h^2*(n-S^3) := by
    rcases Int.prime_three.dvd_or_dvd (show (3:ℤ)∣h^3*(n-S^3) from ⟨_,e⟩)
        with a|a
    · exact dvd_mul_of_dvd_left (dvd_pow (Int.prime_three.dvd_of_dvd_pow a) (by decide)) _
    · exact dvd_mul_of_dvd_right a _
  obtain ⟨k,hk⟩ := t
  refine ⟨k+S*T x y z,?_⟩
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  linear_combination -e+h*hk

theorem Source.prime (s : Source x y z n S h) : IsCoprime h (T x y z) := by
  apply isCoprime_of_prime_dvd (fun a => s.pos.ne' a.1)
  intro p hp ph ht
  have hp' := ph.trans s.prod
  have hs : p∣x+y+z := s.sum ▸ dvd_mul_of_dvd_left ph S
  have aux : ∀ u : ℤ, u^3 = (x+y+z)*u^2 - T x y z*u + x*y*z → p∣u := by
    intro u hu
    exact hp.dvd_of_dvd_pow (show p∣u^3 from hu.symm ▸ dvd_add
      (dvd_sub (dvd_mul_of_dvd_left hs _) (dvd_mul_of_dvd_left ht _)) hp')
  apply s.prim p hp ph (aux x (by unfold T; ring)) (aux y (by unfold T; ring))
  exact aux z (by unfold T; ring)

theorem Source.factor (s : Source x y z n S h) (e : B*Q x y z=h^2*R) :
    h^2 ∣ 3*B := by
  apply (s.prime.pow_left (m := 2)).dvd_of_dvd_mul_right
  refine ⟨B*S^2-R,?_⟩
  have q : Q x y z = (h*S)^2-3*T x y z := by rw [←s.sum]; unfold T Q; ring
  rw [q] at e
  linear_combination -e

#print axioms Source.factor
end ThreeCubesResearch.IDTraceNorm
