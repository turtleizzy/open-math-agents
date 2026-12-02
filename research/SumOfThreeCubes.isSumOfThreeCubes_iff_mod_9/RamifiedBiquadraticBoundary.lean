import RamifiedBiquadraticTrace

/-! Nonvanishing certificates for both independently moving prime boundaries. -/
namespace ThreeCubesResearch.RamifiedBiquadraticBoundary
open CubicPath RamifiedCyclicQuadraticTrace

def fourTrace {R : Type*} [CommRing R] (n : R) (a b c d : Point R) : Point R :=
  chord n (chord n (chord n a (cycle c)) (chord n b (cycle d)))
    (chord n (chord n b (cycle c)) (chord n a (cycle d)))

abbrev F17 := QuadraticAlgebra (ZMod 17) 13 0
abbrev F31 := QuadraticAlgebra (ZMod 31) 9 0

def seed17 : Point F17 := ![1,8,3,3]
def J17 : Point F17 := ![-5,2,9,0]
def C17 : Point F17 := ![⟨-636,2⟩,⟨-2994,10⟩,⟨3327,-9⟩,⟨186,0⟩]

def seed31 : Point F31 := ![1,8,3,3]
def J31 : Point F31 := ![2,10,-9,0]
def A31 : Point F31 := ![⟨1158,-5⟩,⟨2004,-7⟩,⟨-1806,9⟩,⟨174,0⟩]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem first :
    (2:ZMod 17)^3+604=0 ∧ (98613:ZMod 17)=13 ∧
    chord 20 seed17 J17 3=16 ∧
    fourTrace 20 J17 (chord 20 seed17 J17) C17 (fun i => star (C17 i)) 3=⟨0,13⟩ :=
  by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 1000000 in
theorem second :
    (10:ZMod 31)^3-721=0 ∧ (62784:ZMod 31)=9 ∧
    chord 20 seed31 J31 3=10 ∧
    fourTrace 20 A31 (fun i => star (A31 i)) J31 (chord 20 seed31 J31) 3=⟨0,20⟩ :=
  by decide +kernel

theorem norms : (13^2*13:ZMod 17)≠0 ∧ (20^2*9:ZMod 31)≠0 := by decide +kernel

#print axioms first
#print axioms second
#print axioms norms
end ThreeCubesResearch.RamifiedBiquadraticBoundary
