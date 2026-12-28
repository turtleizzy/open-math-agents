import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An integral interpolation frame for three functions at nine sample points. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix
abbrev T := Fin 3 → ℤ
abbrev I := Fin 3 × Fin 3
abbrev W := I → ℤ
abbrev Forms := Matrix I (Fin 3) ℤ

def pack (a b c : T) : W := fun ij => ![a,b,c] ij.1 ij.2

def sample (r : W) (F : Forms) : Matrix I I ℤ :=
  Matrix.of fun i j => r i ^ (j.1.val)*F i j.2

theorem unpack (r : W) (F : Forms) (a b c : T) (i : I) :
    (sample r F *ᵥ pack a b c) i=(F *ᵥ a) i+r i*(F *ᵥ b) i+r i^2*(F *ᵥ c) i := by
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,sample,of_apply,pack]
  simp
  ring

theorem dual (r : W) (F : Forms) (v : W) :
    (sample r F).adjugate *ᵥ (sample r F *ᵥ v)=(sample r F).det • v := by
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]

theorem reconstruct (r : W) (F : Forms) (v : W) :
    sample r F *ᵥ ((sample r F).adjugate *ᵥ v)=(sample r F).det • v := by
  rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec]

theorem unique {r : W} {F : Forms} (d : (sample r F).det≠0) {v w : W}
    (eq : sample r F *ᵥ v=sample r F *ᵥ w) : v=w := by
  have h := congrArg (fun a => (sample r F).adjugate *ᵥ a) eq
  change (sample r F).adjugate *ᵥ (sample r F *ᵥ v)=_ at h
  simp only [dual] at h
  funext i
  exact mul_left_cancel₀ d (congrFun h i)

#print axioms unpack
#print axioms unique

end ThreeCubesResearch.SampleHeight
