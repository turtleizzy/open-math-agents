import SplitMidpointRuling

/-! A finite chord-and-tangent certificate on the diagonal ruling
X^3 + 126 Y^3 + 603 W^3 = 0 over F_31. Every listed point has X=1. -/
namespace ThreeCubesResearch.MarkedRulingOrbit

abbrev P := ZMod 31 × ZMod 31
def T : P := (24,24)
def S : P := (2,5)
def onCurve (p : P) : Bool := decide (1+126*p.1^3+603*p.2^3=0)
def tangent (p q : P) : Bool := decide (1+126*p.1^2*q.1+603*p.2^2*q.2=0)
def chord (p q r : P) : Bool :=
  onCurve p && onCurve q && onCurve r &&
  (if p=q then decide (p≠r) && tangent p r
   else if p=r then tangent p q
   else if q=r then tangent q p
   else decide ((q.1-p.1)*(r.2-p.2)=(q.2-p.2)*(r.1-p.1)))

def moves : List (P × P) :=
  [((24,24),(2,5)), ((13,9),(2,25)), ((2,1),(1,7)),
   ((13,14),(1,20)), ((23,0),(13,8)), ((24,11),(24,27)),
   ((1,4),(1,4)), ((24,27),(24,11)), ((13,8),(23,0)),
   ((1,20),(13,14)), ((1,7),(2,1)), ((2,25),(13,9)), ((2,5),(24,24))]

def check : P → List (P × P) → Bool
  | _, [] => true
  | p, (q,r)::rest => chord p S q && chord T q r && check r rest

theorem order_certificate :
    chord T T S=true ∧ check T moves=true ∧ moves.length=13 ∧
    (moves.map Prod.snd).Nodup ∧ (moves.map Prod.snd).getLast?=some T ∧
    (1:ZMod 31)=(-9)*24 ∧ (126:ZMod 31)≠0 ∧ (603:ZMod 31)≠0 := by
  decide +kernel

theorem ordinary_boundary_example (x y : ZMod 17) :
    ThreeCubesResearch.MidpointSquarefreePencil.quad 2 (-4) 2
      ![3*x+7*y,5*x+5*y,x+y,x]=0 ∧
    ThreeCubesResearch.MidpointPrimeDirections.cubes (3*x+7*y) (5*x+5*y) (x+y)=
      y*(6*x^2+3*x*y+10*y^2) ∧ (3^2-4*6*10 : ZMod 17)=7 := by
  dsimp [MidpointSquarefreePencil.quad,MidpointPrimeDirections.cubes]
  constructor
  · ring
  constructor
  · ring_nf
    rw [show (819:ZMod 17)=3 by decide,show (567:ZMod 17)=6 by decide,
        show (153:ZMod 17)=0 by decide,show (469:ZMod 17)=10 by decide]
    ring
  · decide

#print axioms order_certificate
#print axioms ordinary_boundary_example
end ThreeCubesResearch.MarkedRulingOrbit
