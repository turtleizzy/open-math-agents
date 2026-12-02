import CubicPath
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The cyclic skew trace of a conjugate pair, its exact specialization, and
a nonzero moving-prime boundary on the irreducible direction y³+386=0. -/
namespace ThreeCubesResearch.RamifiedCyclicQuadraticTrace
open CubicPath

def cycle {R : Type*} (p : Point R) : Point R := ![p 1,p 2,p 0,p 3]

def crossTrace {R : Type*} [CommRing R] (n : R) (a b : Point R) : Point R :=
  chord n (chord n a (cycle b)) (chord n b (cycle a))

theorem cycle_on {R : Type*} [CommRing R] {n : R} {p : Point R} (h : On n p) : On n (cycle p) := by
  dsimp [On,cycle] at *
  linear_combination h

theorem trace_on {R : Type*} [CommRing R] {n : R} {a b : Point R} (ha : On n a) (hb : On n b) :
    On n (crossTrace n a b) :=
  chord_on (chord_on ha (cycle_on hb)) (chord_on hb (cycle_on ha))

theorem antisymmetric {R : Type*} [CommRing R] (n : R) (a b : Point R) (i : Fin 4) :
    crossTrace n b a i = -crossTrace n a b i := by
  let A:=chord n a (cycle b)
  let B:=chord n b (cycle a)
  change mix n A B*B i-mix n B A*A i = -(mix n B A*A i-mix n A B*B i)
  ring

abbrev FieldSeed := QuadraticAlgebra ℤ 2088 0
-- Projective coordinates for the two roots of 43t²+100t+46.
def seedA : Point FieldSeed := ![⟨786,-7⟩,⟨588,1⟩,⟨-642,9⟩,⟨258,0⟩]
def seedB : Point FieldSeed := fun i => star (seedA i)

def seedOut : Point ℤ := ![809543110377,4023165745399,-4038145370648,-215279565422]

def rawScale : ℤ := 66095117372203847514162336890880

theorem inputs_on : On 20 seedA ∧ On 20 seedB := by unfold On; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
theorem evaluated (i : Fin 4) :
    crossTrace 20 seedA seedB i = ⟨0,rawScale*seedOut i⟩ := by
  fin_cases i <;> decide +kernel

theorem source_and_output : On (20:ℤ) ![1,8,3,3] ∧ On 20 seedOut ∧
    IsCoprime (seedOut 3) (3*43) := by
  refine ⟨by unfold On; decide +kernel,by unfold On; decide +kernel,?_⟩
  have h : Int.gcd (seedOut 3) (3*43)=1 := by decide +kernel
  exact Int.isCoprime_iff_gcd_eq_one.mpr h

theorem precision :
    rawScale%3^20=3^19 ∨ rawScale%3^20=2*3^19 := by decide +kernel

def boundary : Point (ZMod 43) := ![-7,1,9,0]
def source43 : Point (ZMod 43) := ![1,8,3,3]

theorem at_boundary :
    On 20 boundary ∧ On 20 source43 ∧
    chord 20 source43 boundary 3=40 ∧
    crossTrace 20 boundary (chord 20 source43 boundary) 3=8 := by unfold On; decide +kernel

#print axioms cycle_on
#print axioms trace_on
#print axioms antisymmetric
#print axioms inputs_on
#print axioms evaluated
#print axioms source_and_output
#print axioms precision
#print axioms at_boundary
end ThreeCubesResearch.RamifiedCyclicQuadraticTrace
