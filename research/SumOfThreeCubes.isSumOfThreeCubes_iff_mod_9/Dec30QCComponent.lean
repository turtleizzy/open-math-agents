import Dec29AGIQuintic
import Dec30QCPackCode

/-! A two-parameter component of the quintic norm construction. The additional
square equation cuts out the component over the original parameter line. -/
namespace ThreeCubesResearch.QC

namespace Family

section Formula
variable {R : Type*} [Mul R] [Add R] [Sub R] [Neg R] [Pow R ℕ] [NatCast R]

local instance (n : ℕ) : OfNat R n := ⟨(n : R)⟩

def lin (m x : R) := 3*m + x + 2
def quad (m x : R) := -2*m^2 - 3*m + x - 1
def four (m x : R) :=
  8*m^4 + 4*m^3*x + 23*m^3 + 3*m^2*x + 24*m^2 - 7*m*x^2 - 4*m*x + 11*m + x^3 - 3*x + 2
def branch (m x : R) := -3 * lin m x * four m x
def scale (m x : R) := lin m x ^ 2 * quad m x ^ 3

def headA (m x : R) :=
  lin m x * quad m x * (2*lin m x * quad m x ^ 2 - 3*m*four m x)

def seedB (m x : R) :=
  2*m^6*x^2 - 10*m^6*x - m^6 - 12*m^5*x^2 - 66*m^5*x - 3*m^5 - 24*m^4*x^3 - 63*m^4*x^2 - 153*m^4*x
    - 3*m^4 + 2*m^3*x^4 - 14*m^3*x^3 - 60*m^3*x^2 - 170*m^3*x - m^3 + 45*m^2*x^4 + 54*m^2*x^3 -
    99*m^2*x - 12*m*x^5 - 15*m*x^4 + 36*m*x^3 + 21*m*x^2 - 30*m*x + x^6 + x^5 - 5*x^4 - x^3 + 8*x^2
    - 4*x

def seedC (m x : R) :=
  lin m x * (-8*m^6*x - 16*m^6 - 75*m^5*x - 60*m^5 + 30*m^4*x^2 - 186*m^4*x - 87*m^4 + m^3*x^3 +
    99*m^3*x^2 - 201*m^3*x - 61*m^3 + 12*m^2*x^3 + 117*m^2*x^2 - 108*m^2*x - 21*m^2 - 15*m*x^4 -
    6*m*x^3 + 54*m*x^2 - 30*m*x - 3*m + 2*x^5 - 2*x^4 - 6*x^3 + 10*x^2 - 4*x)

def headD (m x : R) :=
  lin m x * quad m x * m * (x-m-1)

def seedE (m x : R) :=
  2*m^4*x + m^4 + 2*m^3*x^2 + 14*m^3*x + 2*m^3 + 4*m^2*x^2 + 22*m^2*x + m^2 - 6*m*x^3 - 6*m*x^2 +
    12*m*x + x^4 - 3*x^2 + 2*x

def fixF (m x : R) :=
  -5*m^4*x + 2*m^4 - m^3*x^2 - 13*m^3*x + 5*m^3 + 7*m^2*x^2 - 11*m^2*x + 4*m^2 - m*x^3 + 3*m*x^2 -
    3*m*x + m

def headV (m x : R) := lin m x * quad m x ^ 2

def coreU (m x : R) :=
  -m*(x-1)*(m^3+3*m^2-3*m*x+3*m+x^2-2*x+1)

def wFirst (a b c d e f r k : R) :=
  -2*a*b - 2*b*c + 4*b*r + c^2 + 6*d*e*k - 6*e*f*k + 3*f^2*k

def wSecond (a b c d f r z k : R) :=
  -a^2 + 2*a*r - 4*b*r + 2*c*r - 3*d^2*k + 6*d*z*k - 6*f*z*k

def jFirst (b c d e f k : R) :=
  4*b^2*d + b^2*e - 2*b^2*f - 2*b*c*e - e^3*k

def jSecond (a b c d e f r z k : R) :=
  4*a*b*d - a*b*f - a*c*e + b^2*z - b*c*d - 2*b*c*z - 2*b*e*r - 2*b*f*r + c^2*f + 3*d*e*f*k -
    3*e^2*z*k - f^3*k

def jThird (a b c d e f r z k : R) :=
  a^2*d - a*c*z - 2*a*e*r - a*f*r - 2*b*d*r - 2*b*r*z - c*d*r + 4*c*f*r - d^3*k + 3*d*f*z*k + e*r^2
    - 3*e*z^2*k

def jFourth (a d f r z k : R) :=
  -2*a*r*z - 2*d*r^2 + 4*f*r^2 + r^2*z - z^3*k

end Formula

variable {R : Type*} [CommRing R]

local instance codeCast {B D : ℕ} : NatCast (Pack.Code B D) where
  natCast n := @OfNat.ofNat (Pack.Code B D) n _

private abbrev K := Pack.Code (2^100) 32
private abbrev M : K := Pack.Code.first (2^100) 32
private abbrev X : K := Pack.Code.second (2^100) 32

set_option maxHeartbeats 600000

private def wFirstCode : K :=
  wFirst (headA M X) (seedB M X) (seedC M X) (headD M X) (seedE M X) (fixF M X) (scale M X) (branch
    M X)

theorem wFirst_eval (m x : R) :
    wFirst (headA m x) (seedB m x) (seedC m x) (headD m x) (seedE m x) (fixF m x) (scale m x)
      (branch m x) = 0 := by
  exact Pack.Code.checked wFirstCode (by decide +kernel) (by decide +kernel)
    (by decide +kernel) m x

private def wSecondCode : K :=
  wSecond (headA M X) (seedB M X) (seedC M X) (headD M X) (fixF M X) (scale M X) (headV M X)
    (branch M X)

theorem wSecond_eval (m x : R) :
    wSecond (headA m x) (seedB m x) (seedC m x) (headD m x) (fixF m x) (scale m x) (headV m x)
      (branch m x) = 0 := by
  exact Pack.Code.checked wSecondCode (by decide +kernel) (by decide +kernel)
    (by decide +kernel) m x

private def jFirstCode : K :=
  jFirst (seedB M X) (seedC M X) (headD M X) (seedE M X) (fixF M X) (branch M X) - 4*branch M
    X*X*coreU M X^3

theorem jFirst_eval (m x : R) :
    jFirst (seedB m x) (seedC m x) (headD m x) (seedE m x) (fixF m x) (branch m x) = 4*branch m
      x*x*coreU m x^3 := by
  apply sub_eq_zero.mp
  exact Pack.Code.checked jFirstCode (by decide +kernel) (by decide +kernel)
    (by decide +kernel) m x

private def jSecondCode : K :=
  jSecond (headA M X) (seedB M X) (seedC M X) (headD M X) (seedE M X) (fixF M X) (scale M X) (headV
    M X) (branch M X) - -(4*branch M X*X*coreU M X^3)

theorem jSecond_eval (m x : R) :
    jSecond (headA m x) (seedB m x) (seedC m x) (headD m x) (seedE m x) (fixF m x) (scale m x)
      (headV m x) (branch m x) = -(4*branch m x*x*coreU m x^3) := by
  apply sub_eq_zero.mp
  exact Pack.Code.checked jSecondCode (by decide +kernel) (by decide +kernel)
    (by decide +kernel) m x

private def jThirdCode : K :=
  jThird (headA M X) (seedB M X) (seedC M X) (headD M X) (seedE M X) (fixF M X) (scale M X) (headV
    M X) (branch M X)

theorem jThird_eval (m x : R) :
    jThird (headA m x) (seedB m x) (seedC m x) (headD m x) (seedE m x) (fixF m x) (scale m x)
      (headV m x) (branch m x) = 0 := by
  exact Pack.Code.checked jThirdCode (by decide +kernel) (by decide +kernel)
    (by decide +kernel) m x

private def jFourthCode : K :=
  jFourth (headA M X) (headD M X) (fixF M X) (scale M X) (headV M X) (branch M X)

theorem jFourth_eval (m x : R) :
    jFourth (headA m x) (headD m x) (fixF m x) (scale m x) (headV m x) (branch m x) = 0 := by
  exact Pack.Code.checked jFourthCode (by decide +kernel) (by decide +kernel)
    (by decide +kernel) m x

#print axioms wFirst_eval
#print axioms wSecond_eval
#print axioms jFirst_eval
#print axioms jSecond_eval
#print axioms jThird_eval
#print axioms jFourth_eval

end Family

end ThreeCubesResearch.QC
