import Mathlib

/-! A cyclic cubic and its divided expansion on the characteristic three parametrization. -/

namespace ThreeCubesResearch.NX
open Polynomial

set_option maxHeartbeats 2000000

namespace Klein

abbrev F := ZMod 3
variable {R : Type*} [CommRing R]

def phi (x y z : R) := x*y^2+y*z^2+z*x^2
def U (p q : R) := -p*(q-p)^2
def V (p q : R) := -p^2*(q+p)
def W (p q : R) := (q-p)*(q+p)^2

theorem sum (p q : R) : U p q+V p q+W p q=q^3-3*p^3 := by
  unfold U V W
  ring

def core (p q : R) := -p^3*(p-q)^2*(p+q)^2*(p^2+2*q^2)

def polar (x y z i j k : R) :=
  (y^2+2*x*z)*i + (z^2+2*y*x)*j + (x^2+2*z*y)*k

def divided (p q i j k : R) :=
  core p q + polar (U p q) (V p q) (W p q) i j k +
  3*polar i j k (U p q) (V p q) (W p q) + 9*phi i j k

theorem lift (p q i j k : R) :
    phi (U p q+3*i) (V p q+3*j) (W p q+3*k) = 3*divided p q i j k := by
  unfold divided core polar U V W phi
  ring

def rest (p q i j k : R) :=
  p^3*q^3+(p^3-p^2*q)*(i+j+k)+q^2*(p*i-p*j+q*j)

theorem residue (p q i j k : R) (h : (3:R)=0) :
    divided p q i j k= -p^9+q^3*rest p q i j k := by
  have e : core p q = -p^9+p^3*q^6 := by
    unfold core
    linear_combination (p^5*q^4-p^3*q^6)*h
  have s : polar (U p q) (V p q) (W p q) i j k =
      q^3*((p^3-p^2*q)*(i+j+k)+q^2*(p*i-p*j+q*j)) := by
    unfold polar U V W
    linear_combination ((p^6-p^4*q^2+p^3*q^3+p^2*q^4-p*q^5)*i+
      (p^6-p^4*q^2-p^3*q^3+p*q^5)*j+(p^6+2*p^4*q^2-3*p^3*q^3)*k)*h
  unfold divided rest
  rw [e,s,h,show (9:R)=0 by linear_combination 3*h]
  ring

theorem zeroF : (3:F[X])=0 := by
  exact_mod_cast CharP.cast_eq_zero F[X] 3

#print axioms lift
#print axioms residue
#print axioms zeroF

end Klein

end ThreeCubesResearch.NX
