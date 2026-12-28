import Dec27CRLift
import CubicGapPell

/-! A quadratic transformation on the plane conics of x³+y³+z³=1
with an affine output level. Everything here is in cleared coordinates. -/

namespace ThreeCubesResearch.CubicReturn.Amp

def A (r : ℤ) := 1 - 108*r^6
def H (r : ℤ) := 1 + 360*r^6 - 3888*r^12
def L (r : ℤ) := 2*(A r)^2 + 18*A r - 27

def conic (r j u v : ℤ) := A r*u^2 + 36*r^4*u*j + 3*v^2 - 4*r^2*j^2
def E (r j u : ℤ) := 5*A r*j - 27*r^2*(A r+3)*u
def X (r j u v : ℤ) := (u+v)*E r j u + 36*r^4*j^2
def Y (r j u v : ℤ) := (u-v)*E r j u + 36*r^4*j^2
def Z (r j u : ℤ) := (4*A r-2)*j^2 - 6*r^2*u*E r j u - 18*r^2*(A r+3)*u*j
def level (r j u : ℤ) := 8*j^5*(A r*H r*j + L r*(A r+3)*r^2*u)

set_option maxHeartbeats 3000000 in
theorem identity (r j u v : ℤ) :
    (X r j u v)^3 + (Y r j u v)^3 + (Z r j u)^3 =
    level r j u + 2*(u*E r j u + 36*r^4*j^2)*(E r j u)^2*conic r j u v := by
  unfold X Y Z level conic E L H A
  ring

/-- The known point of the conic comes from
(9r⁴,−9r⁴−3r,1+9r³). A line with slope h cuts out the next point. -/
def J (r h : ℤ) := A r + 3*h^2
def N (r h : ℤ) := -2*(-A r*r + 18*r^4 + 3*(6*r^4+r)*h)
def U (r h : ℤ) := -J r h*r + N r h
def V (r h : ℤ) := J r h*(6*r^4+r) + h*N r h

theorem seed (r h : ℤ) : conic r (J r h) (U r h) (V r h) = 0 := by
  unfold conic U V J N A
  ring

def axis (r j u : ℤ) := -A r*u - 18*r^4*j

theorem norm (r j u v : ℤ) :
    (axis r j u)^2 + 3*A r*v^2 =
      A r*conic r j u v - 4*r^2*(27*r^6-1)*j^2 := by
  unfold axis conic A
  ring

theorem level_affine (r j u : ℤ) :
    level r j u = level r j 0 + (8*j^5*L r*(A r+3)*r^2)*u := by
  unfold level
  ring

#print axioms identity
#print axioms seed
#print axioms norm

end ThreeCubesResearch.CubicReturn.Amp
