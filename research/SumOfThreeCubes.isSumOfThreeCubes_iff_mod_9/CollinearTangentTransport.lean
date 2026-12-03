import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

/-! Three tangent residuals of the same plane cubic at three collinear
base points. The formulas apply over arbitrary commutative rings and are
homogeneous, including tangencies whose residual is at infinity. -/
namespace ThreeCubesResearch.CollinearTangentTransport
variable {R : Type*} [CommRing R]

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  e : R
  f : R

namespace Cubic
def eval (g : Cubic R) (x y z : R) : R :=
  x*y*(x-y) + z*(g.a*x^2+g.b*x*y+g.c*y^2) + z^2*(g.d*x+g.e*y) + g.f*z^3

def s (g : Cubic R) : R := g.a+g.b+g.c
def kA (g : Cubic R) : R := g.d-g.a^2-g.a*g.b
def lA (g : Cubic R) : R := g.a^2*g.c-g.a*g.e+g.f
def kB (g : Cubic R) : R := g.b*g.c+g.c^2+g.e
def lB (g : Cubic R) : R := g.a*g.c^2+g.c*g.d+g.f
def kC (g : Cubic R) : R := g.kA+g.kB
def lC (g : Cubic R) : R := g.c*g.s^2+g.e*g.s+g.f

/-- The fixed points on z=0 are (1,0,0), (0,1,0), (1,1,0).
Their tangents are y=-az, x=cz, and y=x+sz respectively. -/
theorem tangent_restrictions (g : Cubic R) (t z : R) :
    g.eval t (-g.a*z) z=z^2*(g.kA*t+g.lA*z) ∧
    g.eval (g.c*z) t z=z^2*(g.kB*t+g.lB*z) ∧
    g.eval t (t+g.s*z) z=z^2*(g.kC*t+g.lC*z) := by
  dsimp [eval,kA,lA,kB,lB,kC,lC,s]
  exact ⟨by ring,by ring,by ring⟩

structure Point (R : Type*) where
  x : R
  y : R
  z : R

def aResidual (g : Cubic R) : Point R := ⟨-g.lA,-g.a*g.kA,g.kA⟩
def bResidual (g : Cubic R) : Point R := ⟨g.c*g.kB,-g.lB,g.kB⟩
def cResidual (g : Cubic R) : Point R := ⟨-g.lC,-g.lC+g.s*g.kC,g.kC⟩

def det (p q r : Point R) : R :=
  p.x*(q.y*r.z-q.z*r.y)-p.y*(q.x*r.z-q.z*r.x)+p.z*(q.x*r.y-q.y*r.x)

/-- A certificate that the three displayed residuals lie on one line. -/
theorem residuals_collinear (g : Cubic R) : det g.aResidual g.bResidual g.cResidual=0 := by
  dsimp [det,aResidual,bResidual,cResidual,kA,kB,kC,lA,lB,lC,s]
  ring
end Cubic

#print axioms Cubic.tangent_restrictions
#print axioms Cubic.residuals_collinear

namespace Example
structure Rep where
  x : ℤ
  y : ℤ
  z : ℤ
  d : ℤ
  deriving DecidableEq
def level (p : Rep) : Prop := p.x^3+p.y^3+p.z^3=36*p.d^3
def prim (p : Rep) : Prop :=
  0<p.d ∧ p.x.natAbs.gcd (p.y.natAbs.gcd (p.z.natAbs.gcd p.d.natAbs))=1
def polar (p q : Rep) : ℤ := p.x^2*q.x+p.y^2*q.y+p.z^2*q.z-36*p.d^2*q.d
def lin (a : ℤ) (p : Rep) (b : ℤ) (q : Rep) : Rep :=
  ⟨a*p.x+b*q.x,a*p.y+b*q.y,a*p.z+b*q.z,a*p.d+b*q.d⟩
def represents (p q : Rep) : Prop :=
  p.d≠0 ∧ p.x*q.d=q.x*p.d ∧ p.y*q.d=q.y*p.d ∧ p.z*q.d=q.z*p.d
def chord (p q : Rep) : Rep := lin (polar q p) p (-polar p q) q

def source : Rep := ⟨20361,-44165,47156,9103⟩
def companion : Rep := ⟨1801190908,-7549036815,7633965263,829231964⟩
def middle : Rep := ⟨3047,4528,-3531,1289⟩
def last : Rep := ⟨11,-32,33,5⟩

theorem decreasing_chords :
    level source ∧ level companion ∧ level middle ∧ level last ∧
    prim source ∧ prim companion ∧ prim middle ∧ prim last ∧ source.d.natAbs.Prime ∧
    middle.d<source.d ∧ last.d<middle.d ∧ companion.d>source.d ∧
    represents (chord source companion) middle ∧ represents (chord middle last) last := by
  norm_num [level,prim,source,companion,middle,last,represents,chord,lin,polar]
  decide
end Example
#print axioms Example.decreasing_chords
end ThreeCubesResearch.CollinearTangentTransport
