import Dec29AGIQuintic

/-! Clearing both parameters in the quintic chart. The highest three terms of
the quintic are arranged to allow common-factor cancellation at y³ = 1. -/
namespace ThreeCubesResearch.QC

open AGI.Quintic

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 3500000

def p0 (u v : R) :=
  -64*u^12 + 7872*u^11*v - 404832*u^10*v^2 + 11142848*u^9*v^3 - 173172816*u^8*v^4 +
    1441813680*u^7*v^5 - 5039543736*u^6*v^6 + 138278160*u^5*v^7 + 559119456*u^4*v^8 -
    16348736*u^3*v^9 - 20861952*u^2*v^10 + 344064*u*v^11 + 262144*v^12

def p1 (u v : R) :=
  280*u^12 - 29088*u^11*v + 1184676*u^10*v^2 - 23159444*u^9*v^3 + 201754188*u^8*v^4 -
    298270836*u^7*v^5 - 3772062288*u^6*v^6 - 1384881696*u^5*v^7 - 1040414400*u^4*v^8 +
    61654592*u^3*v^9 + 55383552*u^2*v^10 + 473088*u*v^11 - 360448*v^12

def p2 (u v : R) :=
  -520*u^12 + 41280*u^11*v - 1162428*u^10*v^2 + 12945764*u^9*v^3 - 29190780*u^8*v^4 -
    203771916*u^7*v^5 - 748851552*u^6*v^6 - 1181192832*u^5*v^7 - 750661056*u^4*v^8 -
    143536640*u^3*v^9 - 55652352*u^2*v^10 + 1406976*u*v^11 + 262144*v^12

def p3 (u v : R) :=
  520*u^8 - 25800*u^7*v + 310320*u^6*v^2 + 62752*u^5*v^3 + 5258400*u^4*v^4 + 10360320*u^3*v^5 +
    8668672*u^2*v^6 + 824832*u*v^7 + 49152*v^8

def p4 (u v : R) :=
  -280*u^4 + 6192*u^3*v + 32352*u^2*v^2 + 46144*u*v^3 + 3072*v^4

def l0 (u v : R) :=
  16*u^8 - 1312*u^7*v + 40576*u^6*v^2 - 561104*u^5*v^3 + 2932772*u^4*v^4 - 74768*u^3*v^5 -
    218096*u^2*v^6 + 3584*u*v^7 + 4096*v^8

def l1 (u v : R) :=
  -52*u^8 + 3372*u^7*v - 70700*u^6*v^2 + 447884*u^5*v^3 + 553500*u^4*v^4 + 645088*u^3*v^5 +
    546416*u^2*v^6 + 5376*u*v^7 - 5120*v^8

def l2 (u v : R) :=
  56*u^7 - 2772*u^6*v + 29652*u^5*v^2 + 157796*u^4*v^3 + 334944*u^3*v^4 + 168816*u^2*v^5 +
    20096*u*v^6

def l3 (u v : R) :=
  -20*u^4 + 688*u^3*v + 304*u^2*v^2

def poly (p q l e f g z n s : R) :=
  p*s^15 + q*n*s^12 + l*n^2*s^9 + e*z^3*n^3*s^6 + f*z^6*n^4*s^3 + g*z^9*n^5

def whole (u v z n s : R) :=
  poly (p0 u v) (p1 u v) (p2 u v) (p3 u v) (p4 u v) 64 z n s

def pNum (a b n s : R) :=
  whole (a^3) (b^3) (a*(a^3-b^3)) n s

def hNum (a b : R) :=
  9*a*b^2*(a^3-b^3)*(a^6-20*a^3*b^3-8*b^6)

def lNum (u v n s : R) :=
  l0 u v*s^9 + l1 u v*n*s^6 + l2 u v*(u-v)*n^2*s^3 + l3 u v*(u-v)^4*n^3

def qNum (a b r n s : R) :=
  6*hNum a b*r*s^5*lNum (a^3) (b^3) n s

theorem p_clear (a b n s : R) :
    pNum (a*b) b (n*s^3) s = b^36*s^15*pack P (a^3) n := by
  unfold pNum whole poly p0 p1 p2 p3 p4 pack P A B C D E G
  ring

theorem h_clear (a b : R) : hNum (a*b) b = b^12*H a := by
  unfold hNum H
  ring

theorem l_clear (a b n s : R) :
    lNum ((a*b)^3) (b^3) (n*s^3) s = b^24*s^9*L a n := by
  unfold lNum l0 l1 l2 l3 L pack W0 W2 A B C D E G
  ring

theorem q_clear (a b r n s : R) :
    qNum (a*b) b r (n*s^3) s = b^36*r*s^14*Q a n := by
  unfold qNum Q
  rw [l_clear, h_clear]
  ring

#print axioms p_clear
#print axioms h_clear
#print axioms q_clear

end ThreeCubesResearch.QC
