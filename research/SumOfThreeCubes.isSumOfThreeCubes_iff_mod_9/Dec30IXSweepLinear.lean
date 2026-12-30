import Dec30IXSweepScale

/-! The second rational direction in a quadratic-to-linear transition, and its price comparison. -/
namespace ThreeCubesResearch.IX.Sweep

set_option maxHeartbeats 1200000

section
variable {R : Type*} [CommRing R]

/-- Removing the common value from the degree two against degree one comparison. -/
theorem lineFactor (x y a b c d e k n G : R) (ha : k*d=G*a) :
    (k*x+n*y)*(d*x+e*y)-G*(a*x^2+b*x*y+c*y^2) =
      y*((e*k+d*n-G*b)*x+(e*n-G*c)*y) := by
  linear_combination x^2*ha

/-- The lift of the second direction loses the leading term. -/
theorem secondLift (k n d e b c G : R) :
    -k*(e*n-G*c)+n*(e*k+d*n-G*b) = G*(k*c-n*b)+n^2*d := by
  ring

end

structure Shared (w g y l : ℝ) : Prop where
  wlo : ξ ≤ w
  whi : w ≤ W
  g0 : 0 ≤ g
  y0 : 0 ≤ y
  price : a-1/2+a*w-η*g-a*y ≤ l
  cap : g+κ*w+c*y ≤ U

variable {w z t g y l h : ℝ}

theorem Shared.large (b : Shared w g y l) (hw : 0 ≤ β w) :
    117/1000 < l ∧ y < w := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := b
  unfold β σ L ξ W η a c κ U at *
  constructor <;> linarith

theorem Shared.zero (b : Shared w g y l) (hw : 0 ≤ β w)
    (hh : g ≤ h) (ht : y ≤ t) :
    σ*(1+2*w)+β w < 2*l+h+t := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := b
  unfold β σ L ξ W η a c κ U at *
  linarith

theorem Shared.root (b : Shared w g y l) (hw : 0 ≤ β w)
    (hh : 0 ≤ h) (lo : L ≤ h+l+t) :
    τ+2*σ*w+β w-l-t < a*(1-t+h) ∧ τ+2*σ*w+β w-l-t < 1-t := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := b
  unfold β σ L ξ W η a c κ U τ at *
  constructor <;> linarith

/-- If the second coefficient is nonzero and the first vanishes,
the lower bound on the second coefficient gives a contradiction. -/
theorem Shared.noZero (b : Shared w g y l) (hw : 0 ≤ β w)
    (hh : g ≤ h) (ht : y ≤ t) (d : ℝ)
    (hd : σ-β w-z ≤ d)
    (hx : d+1/2+l+h ≤ max (h+τ-z) (σ-z-l+1/2+σ*(1+2*w)-t)) : False := by
  have hl := (b.large hw).1
  have hu := b.zero hw hh ht
  have h1 := (margins w b.wlo b.whi).2.1
  unfold τ σ ξ at *
  rcases le_max_iff.mp hx with a1|a1 <;> linarith

theorem Shared.noSmall (b : Shared w g y l) (hw : 0 ≤ β w)
    (hz : 0 ≤ z) (ht : 0 ≤ t) :
    1+β w-z-t-l < 1-max z t := by
  have hl := (b.large hw).1
  have hu := (margins w b.wlo b.whi).2.1
  unfold ξ at hu
  rcases le_total z t with h|h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

theorem Shared.first (d : ℝ) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hd : d ≤ σ-z) (j : 1-max z t ≤ d+1/2+h+l) :
    L ≤ h+l+t := by
  unfold L σ at *
  rcases le_total z t with hy|hy
  · rw [max_eq_right hy] at j; linarith
  · rw [max_eq_left hy] at j; linarith

/-- The two terms contributing to the lift at the second direction,
and the horizontal cost, all have this same upper estimate. -/
theorem Shared.liftBounds (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hh : h+l+t ≤ σ*(1+2*w)) :
    h+1/2+β w ≤ τ+2*σ*w+β w-l-t ∧
    h+(1/2+σ*(1+2*w)-t)+(τ-z)-(1-max z t) ≤ τ+2*σ*w+β w-l-t ∧
    2*(1/2+σ*(1+2*w)-t)+σ-z-l-(1-max z t) ≤ τ+2*σ*w+β w-l-t := by
  unfold β σ L τ at *
  rcases le_total z t with hg|hg
  · rw [max_eq_right hg]
    exact ⟨by linarith,by linarith,by linarith⟩
  · rw [max_eq_left hg]
    exact ⟨by linarith,by linarith,by linarith⟩

#print axioms lineFactor
#print axioms secondLift
#print axioms Shared.large
#print axioms Shared.zero
#print axioms Shared.root
#print axioms Shared.noZero
#print axioms Shared.noSmall
#print axioms Shared.first
#print axioms Shared.liftBounds

end ThreeCubesResearch.IX.Sweep
