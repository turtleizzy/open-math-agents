import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A cubic identity that retains the discriminant as an independent square
test. The proof separates the quadratic relation on the cubic coefficients. -/
namespace ThreeCubesResearch.NormSquare

variable {R : Type*} [CommRing R]

def square (a A e : R) := (A+2*a-8*e)^2+36*e*(a-2*e)
def total (a A e W : R) := 3*(-2*A*e-2*A-W+2*a^2-e^2-e)
def third (a A e W : R) := total a A e W - square a A e
def gap (a A e W : R) :=
  -A^3-6*A^2*a+12*A^2*e-12*A^2-6*A*W+18*A*a*e-6*A*a+6*A*e^2-18*A*e
  -12*W*a+48*W*e-18*W-2*a^3+36*a*e^2-12*a*e+2*e^3-6*e^2

def disc (a A M W : R) := W^2-(M-a*A)*W+(a^2-A)*(A^2-a*M)

def cubic (a A M e W : R) :=
  let j := a+2*M
  27*(j^3*(W+a*(a^2-A))-3*e*j^2*(A*(A-a^2)-a*W)
    +3*e^2*j*(M*(a^2-A)+A*W)-e^3*(M^2-2*a*A*M+A^3-M*W))

def scale (a b B M e : R) := 3*((a+2*M)*b-e*B)

variable {a b c A B C M n W e : R}

set_option maxHeartbeats 1500000 in
theorem universal (hM : M=1-3*e) (hd : disc a A M W=0) :
    4*third a A e W^3 + square a A e^3 + 3*gap a A e W^2 = 4*cubic a A M e W := by
  subst M
  unfold disc at hd
  unfold third square total gap cubic
  dsimp only
  linear_combination 108*(A*a-6*A*e-W+6*a^2-36*a*e+12*a+69*e^2-48*e+8)*hd

structure Coeff (n a b c A B C M W : R) : Prop where
  hA : A=a^2-n*b*c
  hB : B=n*c^2-a*b
  hC : C=b^2-a*c
  hM : M=a^3+n*b^3+n^2*c^3-3*n*a*b*c
  hW : W=n*b*C

namespace Coeff
variable (H : Coeff n a b c A B C M W)
include H

theorem quadratic : disc a A M W = 0 := by
  rw [H.hW,H.hC,H.hA,H.hM]
  unfold disc
  ring

theorem products :
    n*b^3=W+a*(a^2-A) ∧ n*b^2*B=A*(A-a^2)-a*W ∧
      n*b*B^2=M*(a^2-A)+A*W ∧ n*B^3=M^2-2*a*A*M+A^3-M*W := by
  rw [H.hW,H.hA,H.hB,H.hC,H.hM]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem level (e : R) : cubic a A M e W = n*scale a b B M e^3 := by
  obtain ⟨h1,h2,h3,h4⟩ := H.products
  unfold cubic scale
  rw [←h1,←h2,←h3,←h4]
  ring

theorem identity (he : M=1-3*e) :
    4*third a A e W^3 + square a A e^3 + 3*gap a A e W^2 =
    4*(n*scale a b B M e^3) := by
  rw [universal he H.quadratic,H.level]

end Coeff

#print axioms Coeff.identity

end ThreeCubesResearch.NormSquare
