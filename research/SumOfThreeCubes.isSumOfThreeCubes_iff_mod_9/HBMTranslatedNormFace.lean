import HBMTranslatedPolynomialBoundary
import HBMTranslatedTraceCross
import Mathlib.RingTheory.Norm.Basic

/-! The source cubic norm boundaries in the lattice count for the Type II
cover. Coordinates may select either triple in the six-dimensional grid. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedNormFace
open Finset Matrix Module HBMTranslatedGridBoundary HBMTranslatedPolynomialBoundary
open scoped Classical Matrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def entries (b : Basis (Fin 3) ℚ K) (coord : Fin 3→Fin n) : Matrix (Fin 3) (Fin 3) (Form n) :=
  fun i j => ∑ k,MvPolynomial.C ((Algebra.leftMulMatrix b (b k) i j:ℚ):ℝ)*MvPolynomial.X (coord k)

def normForm (b : Basis (Fin 3) ℚ K) (coord : Fin 3→Fin n) := (entries b coord).det

theorem homogeneous (b : Basis (Fin 3) ℚ K) (coord : Fin 3→Fin n) : (normForm b coord).IsHomogeneous 3 := by
  have entry (i j : Fin 3) : (entries b coord i j).IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ (fun _ _ => MvPolynomial.isHomogeneous_C_mul_X ..)
  have mon (i j k l s t : Fin 3) : (entries b coord i j*entries b coord k l*entries b coord s t).IsHomogeneous 3 := ((entry i j).mul (entry k l)).mul (entry s t)
  rw [normForm,det_fin_three]
  exact (((((mon ..).sub (mon ..)).sub (mon ..)).add (mon ..)).add (mon ..)).sub (mon ..)

theorem evaluate (b : Basis (Fin 3) ℚ K) (coord : Fin 3→Fin n) (x : Grid n) :
    atGrid (normForm b coord) x =((Algebra.norm ℚ (HBMTranslatedTraceCross.fieldVector b (x ∘ coord)):ℚ):ℝ) := by
  let f := MvPolynomial.eval (fun i => (x i:ℝ))
  let g := Rat.castHom ℝ
  let a := HBMTranslatedTraceCross.fieldVector b (x ∘ coord)
  have mat : f.mapMatrix (entries b coord)=g.mapMatrix (Algebra.leftMulMatrix b a) := by
    ext i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,f,g,a,entries,HBMTranslatedTraceCross.fieldVector,map_sum,map_smul,map_mul,
      MvPolynomial.eval_C,MvPolynomial.eval_X,Matrix.sum_apply,Matrix.smul_apply,Function.comp_apply,smul_eq_mul,map_intCast]
    exact sum_congr rfl (fun k _ => mul_comm ..)
  rw [atGrid,normForm,Algebra.norm_eq_matrix_det b]
  change f (entries b coord).det=g (Algebra.leftMulMatrix b a).det
  rw [RingHom.map_det,RingHom.map_det,mat]

theorem face (b : Basis (Fin 3) ℚ K) (coord : Fin 3→Fin n) (B H : ℝ) (bp : 0<B) :
    ∃ C : ℕ,∀ (T : ℕ),0<T → ∀ (U : Finset (Grid n)) (z : ℝ),
    let N (x : Grid n) := ((Algebra.norm ℚ (HBMTranslatedTraceCross.fieldVector b (x ∘ coord)):ℚ):ℝ)
    (∀ x∈U,∀ i,(x i).natAbs≤T) → (∀ x∈U,|N x-z|≤H*(T:ℝ)^2) →
    (∀ x∈U,B*(T:ℝ)^3≤|N x|) → U.card≤C*(2*T+1)^(n-1) := by
  simpa only [evaluate] using cubic (normForm b coord) (homogeneous b coord) B H bp

#print axioms face
end ThreeCubesResearch.HBMTranslatedNormFace
