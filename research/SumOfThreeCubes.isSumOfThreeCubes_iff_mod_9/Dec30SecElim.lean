import Dec26GURotateSecant

/-! Polynomial elimination of the input pair sum of the rotated secant. -/
namespace ThreeCubesResearch.SecantMap

open GURotateSecant
set_option maxHeartbeats 1300000

variable {R : Type*} [CommRing R]

def eqG (n m b g : R) := g^3-3*b*g+m-n

def eqS (n m b g s : R) :=
  (3*b^3-b^2*g^2+b*g*(m+2*n)-m^2-m*n-n^2)*s-3*g*n*(n+m)

def eqL (n m b g s l : R) :=
  (2*n+m-2*b*g)*s+2*b*g^2+2*(2*n+m)*g-6*b^2-3*m*l

def coeff (n m b s : R) :=
  b^2*s^2-2*b*s*(m+2*n)+3*n*(m+n)

def num (n m b s l : R) :=
  s*(-3*b*l*m+b*(m+2*n)*s-2*(m^2+m*n+n^2))

def elim (n m b s l : R) :=
  2*b^2*((5*n+4*m)*(n-b*s)+n*(4*n+5*m))+
    s*(m-n)*(n+2*m)*(2*n+m)+9*l*n*m*(n+m)

def surface (n m b s l : R) :=
  m^2*(s^3+3*s*l^2-4*n)+4*(n-b*s)^3

theorem original (n g h s l : R) :
    let m := V n g h
    let b := B g h
    eqG n m b g=0 ∧
    eqS n m b g s=W n g h*s-3*g*n*(n+m) ∧
    eqL n m b g s l=Q n g h*s+P n g h-3*m*l := by
  dsimp only [eqG,eqS,eqL,V,B,Q,P,W]
  constructor
  · ring
  constructor <;> ring

theorem linear (n m b g s l : R) :
    num n m b s l-2*coeff n m b s*g =
      2*eqS n m b g s + b*s*eqL n m b g s l := by
  unfold num coeff eqS eqL
  ring

theorem eliminate (n m b g s l : R) :
    elim n m b s l = -3*n*(n+m)*eqL n m b g s l -
      2*(b*g+m+2*n)*eqS n m b g s-2*b^3*s*eqG n m b g := by
  unfold elim eqL eqS eqG
  ring

theorem back (n m b g s l : R) :
    2*coeff n m b s^2*eqL n m b g s l =
      3*b^3*s*surface n m b s l - 6*(b*s-n)*(b*s-m-n)*elim n m b s l -
      (num n m b s l-2*coeff n m b s*g) *
        (b*(num n m b s l+2*coeff n m b s*g)+2*coeff n m b s*(2*n+m-b*s)) := by
  unfold coeff eqL surface elim num
  ring

#print axioms original
#print axioms eliminate
#print axioms back

end ThreeCubesResearch.SecantMap
