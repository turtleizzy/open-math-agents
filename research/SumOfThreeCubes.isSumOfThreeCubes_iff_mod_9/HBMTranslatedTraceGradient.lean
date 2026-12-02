import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! The trace determinant in HBM 2002 (6.4) is linear in the second
embedding vector. Its derivative along bρ w₂ρ/w₃ρ is the signed product of
the two basis determinants and the embedded norm. This underlies (6.8). -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedTraceGradient
open Finset Matrix
open scoped Matrix
variable {F : Type*} [Field F]
abbrev V3 (F : Type*) := Fin 3→F
abbrev M3 (F : Type*) := Matrix (Fin 3) (Fin 3) F
def rows (a b c : V3 F) : M3 F := Matrix.of ![a,b,c]

/-- The trace of β₁w₁ times the cross product formed from the two
vectors of traces of βᵢw₃, with embedding matrix V for the vⱼ. -/
def h (V W : M3 F) (b t : V3 F) : F :=
  ((b*W 0) ᵥ* V) ⬝ᵥ (((b*W 2) ᵥ* V) ⨯₃ ((t*W 2) ᵥ* V))

theorem determinant (V W : M3 F) (b t : V3 F) :
    h V W b t=(rows (b*W 0) (b*W 2) (t*W 2)).det*V.det := by
  rw [h,triple_product_eq_det,←det_mul (rows (b*W 0) (b*W 2) (t*W 2)) V]
  congr 1
  ext i j
  fin_cases i <;> rfl

theorem h_add (V W : M3 F) (b s t : V3 F) :
    h V W b (s+t)=h V W b s+h V W b t := by
  rw [h,h,h,add_mul,add_vecMul,map_add,dotProduct_add]

theorem h_smul (V W : M3 F) (b t : V3 F) (a : F) :
    h V W b (a • t)=a*h V W b t := by
  unfold h
  rw [smul_mul_assoc,smul_vecMul,map_smul,dotProduct_smul,smul_eq_mul]

def direction (W : M3 F) (b : V3 F) := fun i => b i*W 1 i/W 2 i

theorem directional (V W : M3 F) (b : V3 F) (nz : ∀ i,W 2 i≠0) :
    h V W b (direction W b)= -V.det*W.det*∏ i,b i := by
  classical
  rw [determinant]
  have c : direction W b*W 2=b*W 1 := by
    funext i
    exact div_mul_cancel₀ _ (nz i)
  rw [c]
  let D : M3 F := diagonal b
  have e : rows (b*W 0) (b*W 2) (b*W 1)=rows (W 0) (W 2) (W 1)*D := by
    ext i j;fin_cases i <;> simp [D,rows,mul_diagonal,mul_comm]
  have sw : (rows (W 0) (W 2) (W 1)).det= -W.det := by
    rw [det_fin_three (rows (W 0) (W 2) (W 1)),det_fin_three W]
    simp [rows];ring
  rw [e,det_mul,sw,show D.det=∏ i,b i from det_diagonal]
  ring

theorem line (V W : M3 F) (b t : V3 F) (nz : ∀ i,W 2 i≠0) (s : F) :
    h V W b (t+s • direction W b)=h V W b t+s*(-V.det*W.det*∏ i,b i) := by
  rw [h_add,h_smul,directional V W b nz]

theorem hasDerivAt_line {L : Type*} [NontriviallyNormedField L] (V W : M3 L)
    (b t : V3 L) (nz : ∀ i,W 2 i≠0) (s : L) :
    HasDerivAt (fun z : L => h V W b (t+z • direction W b)) (-V.det*W.det*∏ i,b i) s := by
  simp_rw [line V W b t nz]
  simpa using ((hasDerivAt_id s).mul_const (-V.det*W.det*∏ i,b i)).const_add (h V W b t)

#print axioms directional
#print axioms hasDerivAt_line
end ThreeCubesResearch.HBMTranslatedTraceGradient
