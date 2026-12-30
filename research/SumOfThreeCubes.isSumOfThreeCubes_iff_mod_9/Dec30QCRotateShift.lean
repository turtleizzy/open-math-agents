import Dec30QCRotate

/-! Polynomial remainders for three successive residue comparisons. -/
namespace ThreeCubesResearch.QC

namespace Rotate

variable {R : Type*} [CommRing R]

def first (x v : R) :=
  48*x^3*v^2 - 22*x^3*v + 216*x^2*v^3 - 918*x^2*v^2 + 180*x^2*v + 324*x*v^4 - 54*x*v^3 - 108*x*v^2
    - 6*x*v + 162*v^5 + 270*v^4 + 180*v^3 + 60*v^2 + 10*v

def midDen (u v : R) :=
  -135*u^2*v + 36*u^2 + 117*u*v^2 - 60*u*v + 12*u + 3*v^3 + 16*v^2 - 4*v + 1

def midLeft (u v : R) :=
  1296*u^3*v^2 - 594*u^3*v + 144*u^3 + 648*u^2*v^3 - 2322*u^2*v^2 + 342*u^2*v + 72*u^2 + 108*u*v^4
    + 126*u*v^3 - 600*u*v^2 + 96*u*v + 12*u + 6*v^5 + 22*v^4 + 13*v^3 - 33*v^2 + 7*v + 1

def remDen (u v : R) :=
  -15*u^2*v + 6*u^2 + 39*u*v^2 - 32*u*v + 7*u + 3*v^3 + 2*v^2 - 3*v + 1

def endG (u v : R) :=
  -108*u^2*v + 51*u^2 - 108*u*v^2 + 78*u*v - 15*u - 27*v^3 + 6*v^2 + 6*v - 2

def endP (u v : R) :=
  1296*u^3*v^2 - 1062*u^3*v + 226*u^3 + 1944*u^2*v^3 - 2079*u^2*v^2 + 609*u^2*v - 36*u^2 +
    972*u*v^4 - 918*u*v^3 + 156*u*v^2 + 36*u*v - 6*u + 162*v^5 - 72*v^4 - 46*v^3 + 27*v^2 - 3*v

def endL (u v : R) := (u-v)^2-1+3*remDen u v

def endAxis (u v : R) := (1+9*u)^2*(-1+3*v)*(4-9*v)
def endX (u v : R) := endAxis u v + endP u v
def endY (u v : R) := endAxis u v - endP u v
def endZ (y u v : R) := -2*y^2*(-1+3*v)*endG u v
def endQ (y u v : R) := 2*y^2*endL u v

theorem first_step (y v : R) :
    left y (3*v) = 2*(2*y^3+1)^3 + 3*first (y^3) v := by
  unfold left axis p first
  ring

theorem middle (y u v : R) (hy : y^3 = 1+9*u) :
    den y (3*v) = 81*(2*y^2*midDen u v) ∧
    left y (3*v) = -27*(v+1)^3 + 81*midLeft u v := by
  unfold den left
  rw [hy]
  unfold l axis p midDen midLeft
  constructor <;> ring

theorem last_step (y u v : R) (hy : y^3 = 1+9*u) :
    left y (3*(-1+3*v)) = 729*endX u v ∧
    right y (3*(-1+3*v)) = 729*endY u v ∧
    third y (3*(-1+3*v)) = 729*endZ y u v ∧
    den y (3*(-1+3*v)) = 729*endQ y u v := by
  unfold left right third den
  rw [hy]
  unfold l axis p g endX endY endZ endQ endAxis endP endG endL remDen
  refine ⟨?_,?_,?_,?_⟩ <;> ring

#print axioms first_step
#print axioms middle
#print axioms last_step

end Rotate

end ThreeCubesResearch.QC
