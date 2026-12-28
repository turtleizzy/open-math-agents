import Dec29RyleyLink
import Dec28EBSecForms

/-! A fixed specialization for the local argument at two with odd level. -/
namespace ThreeCubesResearch.PairedNorm

open CubicPath EisensteinResidual FixedGrid NormGrid QuadraticAlgebra

namespace Two

def X : Point ℤ := ![-5362337, 147825, 5349215, 1040337]
def D (b : ℤ) : Point ℤ := ![b*X 1^2, -b*X 0^2-X 2^2, X 1^2, 0]
def Q (b : ℤ) := move (-1) X (D b)
def R₀ := chord (-1) (P (-1) 2) (Q 0)
def T := chord (-1) R₀ (Q 16)

theorem X_on : On (-1) X := by unfold On; decide +kernel

theorem D_tangent (b : ℤ) : mix (-1) X (D b) = 0 := by
  simp [mix,D]
  ring

def vEq (a : ℤ) (k : ℕ) := a % (2^(k+1)) = 2^k

theorem output : vEq (T 0) 25 ∧ vEq (T 1) 24 ∧ vEq (T 2) 25 ∧ vEq (T 3) 24 := by
  unfold vEq
  decide +kernel

def poles (p : Point ℤ) : Vec ℤ := ⟨p 0+p 1+p 2,-p 3,0⟩
def mV (p : Point ℤ) := p 1 + p 2
def mW (p : Point ℤ) := 3 * (p 0 + p 2)
def pureCross (m : Point ℤ → ℤ) (p q : Point ℤ) :=
  delta (poles q) (poles p) (m q) (m p)

abbrev Cross := Point ℤ → Point ℤ → Vec Eis
def K₁ : Cross := fun p q => liftE (deltaS p q)
def K₂ : Cross := deltaC
def K₃ : Cross := fun p q => liftE (pureCross mV p q)
def K₄ : Cross := fun p q => liftE (pureCross mW p q)

/-- Numerator and denominator of the double secant lift before normalization. -/
def top (u : Vec Eis) (k : Cross) := mul (-1:Eis) u
  (mul (-1:Eis) (k (D 0) X) (k R₀ (Q 16)))
def bottom (k : Cross) := mul (-1:Eis) (k (D 16) X) (k (P (-1) 2) (Q 0))

def exactAt (z : Eis) (a : Vec Eis) (k : ℕ) : Prop :=
  ((ev z a).re % 2^k = 0 ∧ (ev z a).im % 2^k = 0) ∧
  (vEq (ev z a).re k ∨ vEq (ev z a).im k)

def splitAt (a : Vec Eis) (k l m : ℕ) : Prop :=
  exactAt ⟨-1,0⟩ a k ∧ exactAt ⟨0,-1⟩ a l ∧ exactAt ⟨1,1⟩ a m

set_option maxHeartbeats 900000 in
theorem first : splitAt (top (liftE (A (-1) 2)) K₁) 26 13 13 ∧
    splitAt (bottom K₁) 18 5 5 := by
  unfold splitAt exactAt vEq
  decide +kernel

set_option maxHeartbeats 900000 in
theorem second : splitAt (top (B (-1) 2) K₂) 12 12 16 ∧
    splitAt (bottom K₂) 4 4 8 := by
  unfold splitAt exactAt vEq
  decide +kernel

set_option maxHeartbeats 900000 in
theorem third : splitAt (top (liftE (V (-1) 2)) K₃) 26 17 17 ∧
    splitAt (bottom K₃) 18 9 9 := by
  unfold splitAt exactAt vEq
  decide +kernel

set_option maxHeartbeats 900000 in
theorem fourth : splitAt (top (liftE (W (-1) 2)) K₄) 22 14 14 ∧
    splitAt (bottom K₄) 12 6 6 := by
  unfold splitAt exactAt vEq
  decide +kernel

#print axioms X_on
#print axioms D_tangent
#print axioms second
#print axioms third
#print axioms fourth
#print axioms output
#print axioms first
end Two

end ThreeCubesResearch.PairedNorm
