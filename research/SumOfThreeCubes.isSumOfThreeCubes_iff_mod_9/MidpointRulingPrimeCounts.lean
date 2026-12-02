import Mathlib.Tactic

/-! Finite reductions of the conjugate ruling elliptic curves in the
direction (-310,298,153) through (49,-47,-24), h=14/93. -/
namespace ThreeCubesResearch.MidpointRulingPrimeCounts

-- x ranges over [x:1]. The final count is the fiber over [1:0].
def planeCount (p a b c d : ℕ) : ℕ :=
  let cubeValues := (List.range p).map fun w => (2*w^3)%p
  let fibers := (List.range p).map fun x =>
    cubeValues.count ((((a*x+b)*x+c)*x+d)%p)
  fibers.sum + cubeValues.count (a%p)

def disc (a b c d : ℤ) := b^2*c^2-4*a*c^3-4*b^3*d-27*a^2*d^2+18*a*b*c*d

def reduced (p t : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let a := 680930*t+177633
  let b := -739970*t
  let c : ℤ := -739970
  (2, (3*(49^2*a+(-47)^2*b+(-24)^2*c))%p,
     (3*(49*a^2-47*b^2-24*c^2))%p,(a^3+b^3+c^3)%p)

abbrev isotropic (p t : ℤ) :=
  (-310*(680930*t+177633)^2+298*(-739970*t)^2+153*(-739970)^2)%p=0

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem reductions :
    (isotropic 13 5 ∧ reduced 13 5=(2,7,7,10) ∧ (disc 2 7 7 10)%13≠0) ∧
    (isotropic 73 51 ∧ reduced 73 51=(2,10,65,56) ∧ (disc 2 10 65 56)%73≠0) ∧
    (isotropic 73 62 ∧ reduced 73 62=(2,2,47,25) ∧ (disc 2 2 47 25)%73≠0) ∧
    (isotropic 199 2 ∧ reduced 199 2=(2,95,114,43) ∧ (disc 2 95 114 43)%199≠0) ∧
    (3*2*7-7^2 : ℤ)%13≠0 := by decide

theorem count13 : planeCount 13 2 7 7 10=16 := by decide
theorem count73a : planeCount 73 2 10 65 56=64 := by decide
theorem count73b : planeCount 73 2 2 47 25=67 := by decide
theorem count199 : planeCount 199 2 95 114 43=211 := by decide

#print axioms reductions
#print axioms count13
#print axioms count73a
#print axioms count73b
#print axioms count199
end ThreeCubesResearch.MidpointRulingPrimeCounts
