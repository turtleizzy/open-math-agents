import Dec30QCRotorLocal
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! The signed theorem is equivalent to existence of a compatible row at the unrestricted critical constant, with six rational local limits. -/
namespace ThreeCubesResearch.QC

namespace Rotor
open Filter Topology
noncomputable section
attribute [local instance] sixSize
variable {P : Base} {x y z : X} {k m : ℕ} {a b : G} {ε : ℝ}


open Stride DyadicCount FX.Mesh RootBarrier
variable {n D C : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {J B Y r p q : ℕ}


open SumOfThreeCubes

def Search (n : ℤ) : Prop :=
  ∃ (F : ℕ → Vec) (P : Base), Row n F ∧ Slow 1 3 F ∧ ∀ j, RationalAt F (P.p j)

def firstSix : Base where
  p := ![3,5,7,11,13,17]
  prime := by intro i; fin_cases i <;> decide
  odd := by intro i; fin_cases i <;> decide
  inj := by decide

theorem constant (P : Base) (h : IsSumOfThreeCubes n) :
    ∃ F, Row n F ∧ Slow 1 3 F ∧ ∀ j, RationalAt F (P.p j) := by
  obtain ⟨x,y,z,e⟩ := h
  let U : Vec := ![x,y,z]
  have val : cube U=n := e.symm
  refine ⟨fun _ => U,⟨fun _ _ _ _ _ _ => by simp,fun _ _ => by simp [val]⟩,
    ⟨sz U^3,0,?_⟩,fun _ => ⟨1,U,by decide,fun _ _ => by simp⟩⟩
  intro q hq
  exact le_mul_of_one_le_right (pow_nonneg (sz_nonneg _) _)
    (one_le_pow₀ (by exact_mod_cast hq))

theorem represents (h : Search n) : IsSumOfThreeCubes n := by
  by_cases c : ∃ z : ℤ, z^3=n
  · obtain ⟨z,rfl⟩ := c
    exact ⟨z,0,0,by simp⟩
  obtain ⟨F,P,f,s,r⟩ := h
  obtain ⟨Z,e,_⟩ := six f s (not_exists.mp c) r
  exact ⟨Z 0,Z 1,Z 2,e.symm⟩

theorem search_iff (n : ℤ) : IsSumOfThreeCubes n ↔ Search n := by
  refine ⟨fun h => ?_,represents⟩
  obtain ⟨F,f⟩ := constant firstSix h
  exact ⟨F,firstSix,f⟩

theorem criterion :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Search n := by
  refine ⟨fun f n h => (search_iff n).mp ((f n).mpr h),?_⟩
  intro f n
  exact ⟨mod_9_of_isSumOfThreeCubes n,fun h => represents (f n h)⟩

#print axioms constant
#print axioms represents
#print axioms search_iff
#print axioms criterion

end
end Rotor

end ThreeCubesResearch.QC
