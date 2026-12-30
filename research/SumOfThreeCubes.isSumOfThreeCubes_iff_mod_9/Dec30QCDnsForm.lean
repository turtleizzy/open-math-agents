import Dec30QCSplSharp
import Dec30QCSftFinal

/-! The binary cubic on the full lattice of a reduced rational slope. -/
namespace ThreeCubesResearch.QC

namespace Dns

open CubicPath PrimeDenominatorForms CubicValueCRT Spl

variable {n i j h k u v w a b c d s t : ℤ} {p M : ℕ}

def F {R : Type*} [CommRing R] (i j h s t : R) :=
  let m := h*s+j*t
  (j*m-2*s)^3+((i-j)*m+2*s)^3+((j-i)*m-s)^3

def coefficients (a b c d e f : ℤ) : Point ℤ :=
  ![a^3+b^3+c^3,3*(a^2*d+b^2*e+c^2*f),3*(a*d^2+b*e^2+c*f^2),d^3+e^3+f^3]

def poly (i j h : ℤ) := coefficients (j*h-2) ((i-j)*h+2) ((j-i)*h-1)
  (j*j) ((i-j)*j) ((j-i)*j)

theorem cube (a b c d e f s t : ℤ) :
    value (coefficients a b c d e f) s t=
      (a*s+d*t)^3+(b*s+e*t)^3+(c*s+f*t)^3 := by
  simp [value,coefficients,form]
  ring

theorem val (i j h s t : ℤ) : value (poly i j h) s t=F i j h s t := by
  rw [poly,cube]
  simp only [F]
  congr 2 <;> ring

theorem in_plane (i j h s t : ℤ) :
    let P := Row.lin (Row.first i j h) (Row.second i j) s t
    F i j h s t=P.x^3+P.y^3+P.z^3 := by
  rw [Row.basis]
  rfl

theorem transport {R : Type*} [CommRing R] {i j k : R}
    (e : i=k*j) (h s t : R) :
    F i j h (j^2*s) (t-h*j*s)=j^6*Sft.G k t s := by
  rw [Sft.formula,e]
  simp only [F]
  ring

theorem at_den {R : Type*} [CommRing R] {i h : R} (e : i*h+3=0) (s : R) :
    F i 0 h s 0=(-s)^3 := by
  have q : i*h= -3 := by linear_combination e
  simp [F,←mul_assoc,q]
  ring

theorem mapF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i j h s t : R) :
    f (F i j h s t)=F (f i) (f j) (f h) (f s) (f t) := by simp [F,show f 2=2 by rw [show (2:R)=1+1 by ring,map_add,map_one]; ring]

theorem castF {R : Type*} [CommRing R] (i j h s t : ℤ) :
    ((F i j h s t:ℤ):R)=F (i:R) j h s t := by
  exact mapF (Int.castRingHom R) i j h s t

#print axioms val
#print axioms in_plane
#print axioms transport
#print axioms at_den

end Dns

end ThreeCubesResearch.QC
