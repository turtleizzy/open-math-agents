import CubicGapExceptionalPlaceSelection
import CubicGapExceptionalStandardForms

/-! A single rational parameter in an arbitrarily specified open real
window gives integral affine points at any prescribed finite set of primes. -/
noncomputable section
namespace ThreeCubesResearch.CubicGapExceptionalPolarBase
open CubicPath CubicGapExceptionalEveryTargetCenter CubicGapExceptionalStandardForms
open CubicGapExceptionalLocalWindows CubicGapCrossedGeometry
local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem map_chart {R K : Type*} [CommRing R] [CommRing K] (φ : R →+* K)
    (A : Coefficients) (x y : R) : φ ∘ chart A x y=chart A (φ x) (φ y) := by
  funext i
  simp [chart,TangentPencil.atBinary]

def window (q : ℕ) [Fact q.Prime] (A : Coefficients) : Set (Fin 2→ℚ_[q]) :=
  {X | Integral (chart A (X 0) (X 1))}

theorem window_open (q : ℕ) [Fact q.Prime] (A : Coefficients) : IsOpen (window q A) := by
  let f (x : Fin 2→ℚ_[q]) := (x 0,x 1)
  exact IsOpen.preimage (f:=f) ((continuous_apply 0).prodMk (continuous_apply 1)) (chart_open A)

theorem window_hit {n : ℤ} (W : Ordinary n) (q : ℕ) [Fact q.Prime] :
    (window q (F n W.x W.y W.z W.e)).Nonempty := by
  let A := F n W.x W.y W.z W.e
  obtain ⟨s,t,h,R,hn,unit,pt⟩ := W.locallyIntegral q Fact.out
  have eq₀ : chart A s t=scale h (fun i => (R i:ℚ)) := (specialization ..).trans pt
  let φ := Rat.castHom ℚ_[q]
  have eq₁ : chart A (φ s) (φ t)=scale (φ h) (fun i => (R i:ℚ_[q])) := by
    rw [←map_chart φ A s t,eq₀]
    funext i
    simp [φ,scale]
  refine ⟨![φ s,φ t],?_⟩
  change Integral (chart A (φ s) (φ t))
  rw [eq₁,scale_iff _ ((map_ne_zero φ).mpr hn)]
  exact at_prime q R unit

theorem build {n : ℤ} (W : Ordinary n) (S : Finset Nat.Primes) (openWindow : Set (Fin 2→ℝ))
    (op : IsOpen openWindow) (ne : openWindow.Nonempty) :
    ∃ x : Fin 2→ℚ, (fun i => (x i:ℝ))∈openWindow ∧ ∀ p : S,
      Integral (chart (F n W.x W.y W.z W.e) (x 0:ℚ_[p.1.1]) (x 1:ℚ_[p.1.1])) := by
  exact CubicGapExceptionalPlaceSelection.vector S openWindow (fun p => window p.1.1 (F n W.x W.y W.z W.e)) op ne
    (fun p => window_open ..) (fun p => window_hit W p.1.1)

#print axioms build
end ThreeCubesResearch.CubicGapExceptionalPolarBase
