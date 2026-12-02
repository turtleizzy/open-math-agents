import CubicGapExceptionalContraction
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp

/-! Polynomial parameterizations of the moving cubic and each rational
exceptional conic, including recovery in every completion of the rationals. -/
namespace ThreeCubesResearch.CubicGapExceptionalParametrization
open CubicGapExceptionalContraction
variable {K : Type*} [CommRing K]

def move (a b c d k : K) (P : Fin 4 → K) := exceptional a b c d k (P 0) (P 1) (P 2) (P 3)
def invol (k : K) (P : Fin 4 → K) : Fin 4 → K := ![k*P 3,P 2,k*P 1,P 0]
def retr (a b c d k : K) (P : Fin 4 → K) (i : Fin 4) :=
  move a b c d k (invol k P)*P i+k*move a b c d k P*invol k P i

theorem retrieved {a b c d k : K} {P : Fin 4 → K} (z : move a b c d k P=0) :
    retr a b c d k P = fun i => move a b c d k (invol k P)*P i := by
  funext i; simp [retr,z]

theorem parametrizes [IsDomain K] {a b c d k : K} (kn : k≠0) (P : Fin 4→K) :
    move a b c d k (retr a b c d k P)=0 := by
  let z := move a b c d k (invol k P)
  let w := k*move a b c d k P
  have h := connector a b c d k (P 0) (P 1) (P 2) (P 3) z w
  change k*exceptional a b c d k (z*P 0+w*k*P 3) (z*P 1+w*P 2)
      (z*P 2+w*k*P 1) (z*P 3+w*P 0) =
    (z^2-k*w^2)*(k*z*move a b c d k P-w*z) at h
  have eqn : k*z*move a b c d k P-w*z=0 := by dsimp [w]; ring
  rw [eqn,mul_zero,mul_eq_zero] at h
  have zz := h.resolve_left kn
  simpa [move,retr,invol,z,w,mul_assoc] using zz

def conic (A B D c : K) (X : Fin 3→K) := A*(X 0)^2+2*B*X 0*X 1+D*(X 1)^2-c*(X 2)^2
def bil (A B D c : K) (P X : Fin 3→K) :=
  A*P 0*X 0+B*(P 0*X 1+P 1*X 0)+D*P 1*X 1-c*P 2*X 2

def project (A B D c : K) (P X : Fin 3→K) (i : Fin 3) :=
  conic A B D c X*P i-2*bil A B D c P X*X i

theorem conic_project (A B D c : K) (P X : Fin 3→K) :
    conic A B D c (project A B D c P X)=(conic A B D c X)^2*conic A B D c P := by
  unfold conic project bil; unfold conic; ring

theorem project_recovered {A B D c : K} (P : Fin 3→K) {X : Fin 3→K} (z : conic A B D c X=0) :
    project A B D c P X=fun i => -(2*bil A B D c P X)*X i := by
  funext i; simp [project,z]

theorem project_mem {A B D c : K} {P : Fin 3→K} (h : conic A B D c P=0) (X : Fin 3→K) :
    conic A B D c (project A B D c P X)=0 := by simp [conic_project,h]

variable [TopologicalSpace K] [IsTopologicalRing K]
theorem continuous_retr (a b c d k : K) : Continuous (retr a b c d k) := by
  apply continuous_pi; intro i
  unfold retr move exceptional level polar
  have hi : Continuous (fun X : Fin 4→K => invol k X i) := by
    fin_cases i <;> dsimp [invol] <;> fun_prop
  dsimp [invol]; fun_prop (disch := assumption)

theorem continuous_project (A B D c : K) (P : Fin 3→K) : Continuous (project A B D c P) := by
  apply continuous_pi; intro i; unfold project conic bil; fun_prop

#print axioms parametrizes
#print axioms conic_project
#print axioms continuous_retr
#print axioms continuous_project
end ThreeCubesResearch.CubicGapExceptionalParametrization
