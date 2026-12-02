import Mathlib.Tactic

/-! Exact affine traces of the first tangent on the conjugate elliptic
rulings at q=911. A data row stores a quadratic endpoint (A+√D B)/k
and the rational third endpoint X/e of its conjugate chord. -/
namespace ThreeCubesResearch.MidpointRulingTrace

structure V3 where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq

def cubes (u : V3) := u.x^3+u.y^3+u.z^3
def polar (u v : V3) := u.x^2*v.x+u.y^2*v.y+u.z^2*v.z
def scale (c : ℤ) (u : V3) : V3 := ⟨c*u.x,c*u.y,c*u.z⟩
def sub (u v : V3) : V3 := ⟨u.x-v.x,u.y-v.y,u.z-v.z⟩
def cross (u v : V3) : V3 :=
  ⟨u.y*v.z-u.z*v.y,u.z*v.x-u.x*v.z,u.x*v.y-u.y*v.x⟩
def D : ℤ := -34613445

structure Row where
  A : V3
  B : V3
  k : ℤ
  X : V3
  e : ℤ

def good (r : Row) : Bool :=
  decide (0<r.k ∧ 0<r.e ∧ cubes r.A+3*D*polar r.B r.A=2*r.k^3 ∧
    3*polar r.A r.B+D*cubes r.B=0 ∧ cubes r.B≠0 ∧
    scale (r.k*cubes r.B) r.X =
      scale r.e (sub (scale (cubes r.B) r.A) (scale (3*polar r.B r.A) r.B)) ∧
    cubes r.X=2*r.e^3 ∧ Nat.gcd r.e.natAbs
      (Nat.gcd r.X.x.natAbs (Nat.gcd r.X.y.natAbs r.X.z.natAbs))=1 ∧
    r.e%911≠0)

def diff (r s : Row) := sub (scale s.e r.X) (scale r.e s.X)

def row0 : Row := ⟨⟨71080736171738105778320875,-68183173098541874405603243,-34804704703231419201636036⟩,
  ⟨410010081846816562605,-381882469585656896109,-244541373610226533524⟩,354132301446975814250176,
  ⟨2157904627105111618573493083495,-3023655174876760938238079212903,2601541918090748019064738798080⟩,181436598439471304164729931424⟩

def row1 : Row := ⟨⟨-35219457157986451805177285,47438838921508345370277629,43150759157005221492751410⟩,
  ⟨-2660277231288137446875,3697130403458228581875,-2609909452249655041350⟩,32934304034568750725266368,
  ⟨3514934909499068164393266912035405,-4899537515553586858742012085895757,4203152676589014478164662404990560⟩,319905276929994500705624377829856⟩

def row2 : Row := ⟨⟨443800047435794207695393625,-293568498270838529976273073,33381249445518668349259254⟩,
  ⟨-10872284219071696822905,21616869229703446470849,-33061401928036363783986⟩,322614526618194966781910336,
  ⟨4166252141422559920943295772138473295,-3390752278844740774706330342709299023,1732374445386188414615805259492646880⟩,2680779837628931336041481412190068384⟩

theorem rows : good row0=true ∧ good row1=true ∧ good row2=true := by decide
theorem line :
    cross (diff row0 row1) (diff row0 row2)=⟨0,0,0⟩ ∧
    cross (diff row0 row1) ⟨-310,298,153⟩≠⟨0,0,0⟩ ∧
    row0.e%31≠0 ∧ row1.e%31=0 ∧ row2.e%31≠0 := by decide

def old : V3 := ⟨49,-47,-24⟩
def dir : V3 := ⟨-310,298,153⟩
def realDiff (r s : Row) := sub (scale r.k s.A) (scale s.k r.A)
def imagDiff (r s : Row) := sub (scale r.k s.B) (scale s.k r.B)
def mix (u v w : V3) := u.x*v.x*w.x+u.y*v.y*w.y+u.z*v.z*w.z

-- Differential of the old base-quadric equation after clearing 93.
def tangentQuadric (x : V3) (s : ℤ) :=
  6*93*mix dir old x+3*14*polar dir x+
    (3*93*polar dir old+2*14*cubes dir)*s

theorem tangent_origin :
    polar old row0.A=2*row0.k ∧ polar old row0.B=0 ∧
    cross (realDiff row0 row1) dir=⟨0,0,0⟩ ∧
    cross (imagDiff row0 row1) dir=⟨0,0,0⟩ ∧
    cross (realDiff row0 row2) dir=⟨0,0,0⟩ ∧
    cross (imagDiff row0 row2) dir=⟨0,0,0⟩ ∧
    tangentQuadric (scale (row1.k*dir.x) row0.A) (realDiff row0 row1).x=0 ∧
    tangentQuadric (scale (row1.k*dir.x) row0.B) (imagDiff row0 row1).x=0 ∧
    cross row0.B dir≠⟨0,0,0⟩ := by decide

/-- The difference of a ternary level and the product of the three joining
lines is a plane cubic. Its quadratic-in-z coefficient is affine-linear in
x, and its cubic-in-z coefficient is constant. The two matched parallel
lines at z=±r force the affine residual line. -/
theorem residual_line {k : Type*} [Field k] [CharZero k]
    (c₀ c₁ : k → k) (l m n x z r : k) (hr : r≠0)
    (plus : c₀ x+c₁ x*r+(l*x+n)*r^2+m*r^3=0)
    (minus : c₀ x+c₁ x*(-r)+(l*x+n)*(-r)^2+m*(-r)^3=0)
    (third : c₀ x+c₁ x*z+(l*x+n)*z^2+m*z^3=0)
    (newPoint : z^2≠r^2) : l*x+m*z+n=0 := by
  have hopen : (2:k)*r≠0 := mul_ne_zero (by norm_num) hr
  have h : ((2:k)*r)*((z^2-r^2)*(l*x+m*z+n))=0 := by
    linear_combination 2*r*third-(r+z)*plus-(r-z)*minus
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hopen)).resolve_left
    (sub_ne_zero.mpr newPoint)

/-- Three distinct roots force the whole quadratic restriction to vanish. -/
theorem third_quadric {k : Type*} [Field k] {a b c s : k} (hs : s≠0) (hs' : s≠1)
    (h0 : c=0) (h1 : a+b+c=0) (h2 : a*s^2+b*s+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h : a*s*(s-1)=0 := by linear_combination h2-s*h1+(s-1)*h0
  have ha := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hs'))).resolve_right hs
  exact ⟨ha,by linear_combination h1-h0-ha,h0⟩

/-- The determinant on a join between opposite rulings through [1:0:0:0]. -/
theorem segre_join {k : Type*} [Field k] (s a b c d : k) (hs : s≠0) (hs' : s≠1)
    (det : ((1-s)*a+s*c)*0-((1-s)*b)*(s*d)=0) : b=0 ∨ d=0 := by
  have h : (1-s)*s*(b*d)=0 := by linear_combination -det
  exact mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hs')) hs))

#print axioms residual_line
#print axioms third_quadric
#print axioms segre_join
#print axioms tangent_origin
#print axioms rows
#print axioms line
end ThreeCubesResearch.MidpointRulingTrace
