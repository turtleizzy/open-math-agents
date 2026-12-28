import Mathlib

/-! A rational trace on a cubic twist.
Write i² = -3. The conjugate points p ± iq and v ± i n l q
have chord slope n l. The polynomial proof allows q = 0. -/
namespace ThreeCubesResearch.ID.Orbit.Trace

variable {F : Type} [CommRing F]

theorem chord {n l p q v m : F} (h : 2*l*v=3*(p^2-q^2))
    (hm : v^2-3*(n*l*q)^2=n*(p^3-9*p*q^2)-m) :
    n*(n*l^2-2*p)^3-(n*l*(p-(n*l^2-2*p))-v)^2=m := by
  linear_combination n*(3*p-l^2*n)*h-hm

def K (t : F) := t^2+3
def M (p q : F) := p^2+3*q^2
def L (t p q : F) := (p^2-q^2)*t-4*p*q
def R (n p q : F) := n*(p^3-9*p*q^2)-1
def I (n p q : F) := 3*n*q*(p^2-q^2)
def N (n t p q : F) := R n p q+I n p q*t
def A (n t p q : F) := 2*t*R n p q+(t^2-3)*I n p q
def Z (n t p q : F) := 12*K t*N n t p q
def D (n t p q : F) := 3*K t*(n*(M p q^2+3*L t p q^2)+8*p)
def slope (t p q : F) := 3*K t*(p^2-q^2)
def H (n t p q : F) :=
  n*slope t p q*(Z n t p q*p-D n t p q)-6*Z n t p q*N n t p q

theorem real (t r i : F) :
    36*(r+i*t)^2-3*(K t*i)^2=12*K t*(r+i*t)*r-3*(2*t*r+(t^2-3)*i)^2 := by
  unfold K
  ring

theorem denominator (n t p q : F) :
    n*slope t p q^2-2*(Z n t p q*p)=D n t p q := by
  unfold slope Z D K L M N R I
  ring

theorem trace (n t p q : F) :
    n*D n t p q^3-H n t p q^2 =
    Z n t p q^3+3*(A n t p q*Z n t p q)^2 := by
  let z := Z n t p q
  let a := A n t p q
  let u := N n t p q
  let l := slope t p q
  have e : 2*l*(6*z*u)=3*((z*p)^2-(z*q)^2) := by
    unfold l z slope Z u
    ring
  have v : n*l*(z*q)=z*K t*I n p q := by unfold l slope I;ring
  have re : 36*u^2-3*(K t*I n p q)^2=z*R n p q-3*a^2 :=
    real t (R n p q) (I n p q)
  have e' : (6*z*u)^2-3*(n*l*(z*q))^2 =
      n*((z*p)^3-9*(z*p)*(z*q)^2)-(z^3+3*(a*z)^2) := by
    rw [v]
    unfold R at re
    linear_combination z^2*re
  have h := chord e e'
  change n*(n*slope t p q^2-2*(Z n t p q*p))^3-
    (n*slope t p q*(z*p-(n*slope t p q^2-2*(Z n t p q*p)))-6*z*u)^2=_ at h
  rw [denominator] at h
  exact h

#print axioms chord
#print axioms real
#print axioms denominator
#print axioms trace

end ThreeCubesResearch.ID.Orbit.Trace
