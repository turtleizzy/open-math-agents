import Dec29AGIMobius

/-! An explicit degree-seven curve on the parameter plane. -/
namespace ThreeCubesResearch.AGI.Seven
open Mobius
variable {R : Type*} [CommRing R]

def L (s : R) := s^2+27
def Q (s : R) := s^2+18*s+189
def A (s : R) := s^3+36*s^2+675*s+6804
def F (s : R) := s^4+54*s^3+1512*s^2+24786*s+250047
def G (s : R) := s*F s+1259712
def H (s : R) := s^8+108*s^7+5913*s^6+209952*s^5+5303475*s^4+
  97548948*s^3+1295318547*s^2+11666192832*s+58773123072

theorem coordinates (n t : R) :
    let s := n*t^3
    let p : R := -324
    let q := t*Q s
    let v := 108*t^2
    beta n p q v = 108*t*L s*A s ∧
    gamma n p q v = -324*t^2*L s^2 ∧
    U n p q = -L s*G s ∧
    V n p v = -1259712*L s ∧
    W n q v = t^3*L s*F s := by
  intro s p q v
  dsimp [p,q,v,s,beta,gamma,U,V,W,Q,A,L,G,F]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem cube (s : R) :
    A s^3+27*s*L s^3 = F s*G s := by
  unfold A L G F
  ring

theorem third (s : R) :
    G s^2-s*F s*G s+s^2*F s^2 = L s*H s := by
  unfold G F L H
  ring

theorem remainders (s : R) :
    Q s = 18*(s+9)+L s ∧
    A s = 648*(s+9)+L s*(s+36) ∧
    F s = 23328*(s+9)+L s*(s^2+54*s+1485) ∧
    G s = 209952*(s+3)+L s*(s^3+54*s^2+1485*s+23328) ∧
    H s = 9183300480*(s+3)+L s*(s^6+108*s^5+5886*s^4+207036*s^3+
      5144553*s^2+91958976*s+1156415616) := by
  unfold Q A G F H L
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

def dF (s : R) := 4*s^3+162*s^2+3024*s+24786
def dG (s : R) := F s+s*dF s

theorem coprime (s : R) :
    (-28*s^2-4026*s-162)*F s+
      (7*s^3+1101*s^2+15093*s+210519)*dF s = 5177416320 ∧
    (-4285*s^3-41037*s^2-3139857*s-21939093)*G s+
      (857*s^4+17463*s^3+835083*s^2+11534805*s+132269760)*dG s = 5436717957504 := by
  unfold dG G F dF
  exact ⟨by ring, by ring⟩

theorem second_point {n z r : R} (hr : r = 1-n*z^3) :
    (-n*(1+n*z^3))^2 = 4*(n*z)^3+n^2*r^2 := by
  rw [hr]
  ring

theorem kappa (n d : R) :
    (2*d+n)^2 = 4*d*(d+n)+n^2 := by ring

theorem tangent {x y c : R} (he : y^2 = 4*x^3+c) :
    9*x^4-3*x*y^2 = -3*x*(x^3+c) := by
  rw [he]
  ring

theorem chord (a b n r x : R) :
    4*x^3+(n*r)^2-(a*x+b)^2 =
      4*x^3-a^2*x^2-2*a*b*x+(n*r-b)*(n*r+b) := by ring

theorem kappa_reduction (n d r : R) :
    r*(2*d+n)-n*r = 2*(r*d) := by ring

theorem isogenous (x b : R) :
    (x^3+b)*(x^3-8*b)^2 = (x^3+4*b)^3-27*b*x^6 := by ring

theorem to_fermat (x y d : R) (he : y^2 = x^3-432*d^2) :
    (36*d+y)^3+(36*d-y)^3 = d*(6*x)^3 := by
  linear_combination 216*d*he

#print axioms coordinates
#print axioms cube
#print axioms third
#print axioms remainders
#print axioms coprime
#print axioms second_point
#print axioms kappa
#print axioms tangent
#print axioms chord
#print axioms kappa_reduction
#print axioms isogenous
#print axioms to_fermat
end ThreeCubesResearch.AGI.Seven
