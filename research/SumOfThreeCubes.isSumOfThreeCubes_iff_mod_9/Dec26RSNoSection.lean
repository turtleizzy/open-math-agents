import Dec26RSSyzygy

/-! Algebra for the function field obstruction, including the three
resultants as norms at a root, and the two degree-three maps. -/
namespace ThreeCubesResearch.RaySufficiency.NoSection

open Syzygy

variable {R : Type*} [CommRing R]

def S (q : R) := q^2-20*q-8
def P (q : R) := 27*q^4+136*q^3+6720*q^2+12288*q+512
def H (q : R) := 27*q^4+712*q^3+4992*q^2+14016*q-64

def F (q z : R) := 8*(1+z)^3-q^2+8*q+12*q*(1+z)
def G (q z : R) := -X q z-Y q z

theorem product (q z : R) : F q z*F q (-z)=D q z := by
  unfold F D
  ring

theorem discr (q : R) :
    64*(1-q)^3-27*q*(q+8)^3= -H q := by
  unfold H
  ring

theorem root {p q z : R} (hp : q*p^3=1) (hz : 2*z= -2+q*p-2*q*p^2) :
    F q z=0 := by
  unfold F
  linear_combination
    ((2+2*z)^2+(2+2*z)*(q*p-2*q*p^2)+(q*p-2*q*p^2)^2+6*q)*hz-
    q*(8*q*p^3-12*q*p^2+6*q*p-q+8)*hp

def A (q p : R) := q-4-6*q*p^2
def B (q p : R) := q^2+64*q+16-3*q*(5*q-32)*p+3*q*(q^2+2*q+24)*p^2
def C (q p : R) := q-4-3*q*p+6*q*p^2

theorem valueF {p q z : R} (hp : q*p^3=1) (hz : 2*z= -2+q*p-2*q*p^2) :
    -F q (-z)=2*(q+8)*A q p := by
  have h := root hp hz
  unfold F A at *
  linear_combination h-12*(2*z-2+q*p-2*q*p^2)*hz-48*q*(p-1)*hp

theorem valueG {p q z : R} (hp : q*p^3=1) (hz : 2*z= -2+q*p-2*q*p^2) :
    G q z=4*(q+8)*B q p := by
  have h := root hp hz
  unfold F G X Y B at *
  linear_combination (-q^2+8*q+8*z^3-48*z^2+144*z-304)*h+
    (12*(q^2-8*q+88)*(2*z-2+q*p-2*q*p^2)+2*(-30*q^2-48*q+1536))*hz+
    48*q*(p-1)*(q^2-8*q+88)*hp

theorem valueGbar {p q z : R} (hp : q*p^3=1) (hz : 2*z= -2+q*p-2*q*p^2) :
    G q (-z)=4*q*(q-1)*(q+8)*C q p := by
  have h := root hp hz
  unfold F G X Y C at *
  linear_combination (3*q^2+24*q+8*z^3)*h-12*q*(q-1)*(q+8)*hz

def N (q a b c : R) := a^3+q^2*b^3+q*c^3-3*q*a*b*c

theorem normA (q : R) : N q (q-4) 0 (-6)=(q+8)*S q := by
  unfold N S
  ring

theorem normB (q : R) :
    N q (q^2+64*q+16) (-3*(5*q-32)) (3*(q^2+2*q+24))=(q-1)^2*(q+8)*P q := by
  unfold N P
  ring

theorem normC (q : R) : N q (q-4) (-3) 6=(q-1)*(q+8)^2 := by
  unfold N
  ring

theorem toCurve {u v d : R} (h : u^3+v^3=d) :
    (36*d*(u-v))^2*(u+v)=(12*d)^3-432*d^2*(u+v)^3 := by
  linear_combination 1728*d^2*h

theorem phi {d x y : R} (h : y^2=x^3+d^2) :
    (y*(x^3-8*d^2))^2=(x^3+4*d^2)^3-27*d^2*x^6 := by
  linear_combination (x^3-8*d^2)^2*h

theorem preimage {z w x y d J : R} (hj : J^2= -3) (hx : z^2+z*w+w^2=3*x)
    (hd : x*(z-w)=2*J*d) (hy : 2*y=x*(z+w)) :
    12*(y^2-x^3-d^2)=0 := by
  linear_combination 3*(2*y+x*(z+w))*hy+4*x^2*hx-
    (x*(z-w)+2*J*d)*hd-4*d^2*hj

theorem fromCurve {x y : R} (h : y^2=x^3-432) :
    (36+y)^3+(36-y)^3=(6*x)^3 := by
  linear_combination 216*h

theorem noPreimage : ∀ x : ZMod 5, x^3-12*x^2+64≠0 := by
  decide

#print axioms product
#print axioms discr
#print axioms root
#print axioms valueF
#print axioms valueG
#print axioms valueGbar
#print axioms normA
#print axioms normB
#print axioms normC
#print axioms toCurve
#print axioms phi
#print axioms preimage
#print axioms fromCurve
#print axioms noPreimage

end ThreeCubesResearch.RaySufficiency.NoSection
