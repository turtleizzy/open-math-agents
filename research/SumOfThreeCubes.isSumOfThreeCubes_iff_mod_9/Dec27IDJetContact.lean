import Mathlib

/-! Conjugate triple contact of an integral polynomial curve with a cubic. -/
namespace ThreeCubesResearch.IDJet

variable {R : Type*} [CommRing R]

def lead (l m : R) := 3*l^3-6*l^2*m+12*l^2+4*m^2
def rootNum (l m : R) := 81*l^8-162*l^6*m-12*l^4*m^3-54*l^3*m^3-
  54*l^2*m^4-18*l*m^5-2*m^6

set_option maxHeartbeats 2000000 in
theorem contact (l m t : R) :
    let L := lead l m
    let u := L+6*l^2*m
    let f := t^2-l-1
    let V := f*(2*(9*l^2-3*l*m+m^2)+6*l^2*t)
    let x := L*(1+t)+u*(t+l+1)+V
    let y := L*(1-t)+u*(t-l-1)-2*m*(3*l+m)*f
    let z := -2*(L+u*t)-V
    let w := L+u*t+2*l*(3*l-2*m)*f
    x^3+y^3+z^3-6*l*w^3=4*f^3*(rootNum l m-162*l^6*m*t) := by
  dsimp [lead,rootNum]
  ring

#print axioms contact
end ThreeCubesResearch.IDJet
