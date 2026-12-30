import Dec30QCRotorCriterion
import Dec30QCTunnelVec

/-! If at most one prime fails a common rational limit, six primes certify its integrality. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}
open Rotor RootBarrier
attribute [local instance] Rotor.sixSize

def nextSix : Base where
  p := ![19,23,29,31,37,41]
  prime := by intro i; fin_cases i <;> decide
  odd := by intro i; fin_cases i <;> decide
  inj := by decide

theorem cluster (f : Row n F) (s : Slow 1 3 F)
    (pair : ∀ {p q}, Primes p q → MeshSharp.AtPrime F p D A ∨ MeshSharp.AtPrime F q D A)
    (nc : ∀ z : ℤ, z^3 ≠ n) (dn : D ≠ 0) :
    ∃ Z : Vec, A=D • Z ∧ cube Z=n ∧ Joint F 1 Z := by
  by_cases e : ∀ j, MeshSharp.AtPrime F (firstSix.p j) D A
  · exact Rotor.center f s e nc dn
  push Not at e
  obtain ⟨i,hi⟩ := e
  have dis : ∀ i j, firstSix.p i ≠ nextSix.p j := by decide
  apply Rotor.center f s (P:=nextSix) _ nc dn
  intro j
  exact (pair ⟨firstSix.prime i,nextSix.prime j,dis i j⟩).resolve_left hi

#print axioms cluster

end
end Tunnel

end ThreeCubesResearch.QC
