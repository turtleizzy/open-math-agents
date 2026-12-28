import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Translating a plane conic on a split level. The last theorem concerns
    integers, and does not assume the translated source coordinates integral. -/

namespace ThreeCubesResearch.Dec27GE.Translate

variable {R : Type*} [CommRing R]

theorem shift (t l s m d : R)
    (hc : 3*d^2+(1+4*t^3)*s^2+12*t^2*m*s+12*t*m^2 = 0) :
    let S := s + 6*t^2*l
    let r := (1 + 4*t^3)*l - m
    S^3+3*S*d^2+4*(t*S-r)^3+4*r^3 =
      12*t*(1+t^3)*l*((1+4*t^3)*l-2*m)*S := by
  dsimp only
  linear_combination (s + 6*t^2*l) * hc

def M (p q : R) := q^3+4*p^3
def K (p q : R) := q^3+p^3

def C (p q h d b : R) :=
    9*q*d^2 + 3*M p q*h^2 + 6*p^2*h*b + p*b^2

theorem translate (p q H d u r : R) :
    3*((q*H)^3+3*(q*H)*d^2+4*(p*H-r)^3+4*r^3) =
      H*C p q (H-p^2*u) d (M p q*u-6*r) +
      p*K p q*u*(12*r-M p q*u)*H := by
  unfold C K M
  ring

theorem diagonal (p q H d u r : R) :
    M p q * C p q (H-p^2*u) d (M p q*u-6*r) =
      p*K p q*(M p q*u-6*r)^2 +
      3*((M p q*H-6*p^2*r)^2 + 3*q*M p q*d^2) := by
  unfold C K M
  ring

theorem integral (n p q H d u r x y : ℤ)
    (hs : q*H = x+y) (hd : d = x-y)
    (hc : C p q (H-p^2*u) d (M p q*u-6*r) = 0)
    (hn : 12*(n + r^3) = p*K p q*u*(12*r-M p q*u)*H) :
    x^3+y^3+(p*H-r)^3 = n := by
  have h := translate p q H d u r
  rw [hc, ← hn, hs, hd] at h
  have hh : 12*(x^3+y^3+(p*H-r)^3) = 12*n := by linear_combination h
  exact mul_left_cancel₀ (by decide : (12:ℤ) ≠ 0) hh

#print axioms shift
#print axioms translate
#print axioms diagonal
#print axioms integral

end ThreeCubesResearch.Dec27GE.Translate
