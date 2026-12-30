import Dec30NXStepSum

/-! A uniform cutoff depending only on degree and family size. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

def scale (r d : ℕ) := 2*(2^r*(2+2*d))+1

def cutoff (r d : ℕ) : ℕ :=
  let b := 2^r*(2+2*d)+1
  let t := scale r d
  let a := t*(b+t*d+1)+1
  2*a+d+t+2+t*((d+4)*2^r)

variable {p r d : ℕ} [hp : Fact p.Prime]

theorem size (h : cutoff r d<p) : 2<p ∧ scale r d*((d+4)*2^r)<p := by
  unfold cutoff at h
  dsimp only at h
  omega

theorem limited (h : cutoff r d<p) (f : (ZMod p)[X]) (w : f.natDegree≤d) (j : OddRoot f) :
    -((2+2*(d:ℤ))*p) ≤ (scale r d:ℤ)*totalChar f := by
  let b := 2^r*(2+2*d)+1
  let t := scale r d
  let a := t*(b+t*d+1)+1
  change 2*a+d+t+2+t*((d+4)*2^r)<p at h
  have s : t+1=2*b := by unfold t b scale;ring
  have c : t*(a+b+t*d+1)<2*a*b := by
    rw [show 2*a*b=(t+1)*a by rw [s];ring]
    have e : t*(b+t*d+1)<a := Nat.lt_succ_self _
    nlinarith only [e]
  exact lower (by omega) (by omega) c (by omega) s f w j

#print axioms limited

end Step

end ThreeCubesResearch.NX
