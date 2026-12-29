import Dec29GridDetImages

/-! A determinant using all three embeddings of each of the three factors. -/
namespace ThreeCubesResearch.GridDet

open NormGrid EisensteinResidual QuadraticAlgebra SumOfThreeCubes

variable {n a : ℤ} {q : Eis} {A : Vec ℤ} {B : Vec Eis}
open CubicBalance.CREstimate
noncomputable section
variable {z X Y : ℂ}

def table (x y z r s t u i j b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x, c*t, b*i; b*j, y, w*b*r; c*s, w^2*c*u, z]

def grid (X Y z : ℂ) (q : Eis) (A : Vec ℤ) (B : Vec Eis) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  table ((X+Y)*I₀ z A) ((X*w^2+Y*w)*I₀ (z*w) A)
    ((X*w+Y*w^2)*I₀ (z*w^2) A)
    (I₁ z B) (I₁ (z*w) B) (I₁ (z*w^2) B) (I₂ z B)
    (I₂ (z*w) B) (I₂ (z*w^2) B) (emb q) (emb (star q))

theorem weights (hs : X+Y= -2) (hp : 2*X*Y=3) :
    (X+Y)*(X*w^2+Y*w)*(X*w+Y*w^2)=1 := by
  have h : (X+Y)*(X*w^2+Y*w)*(X*w+Y*w^2)=X^3+Y^3 := by
    convert split_norm 0 Y X using 1 <;> ring
  rw [h]
  linear_combination ((X+Y)^2-2*(X+Y)+4-3*X*Y)*hs+3*hp

theorem entries (x y z r s t u i j b c : ℂ) :
    (table x y z r s t u i j b c).det =
      x*y*z + w*c*(b*c)*(r*s*t) + w^2*b*(b*c)*(u*i*j) -
      (b*c)*(x*r*u+y*s*i+z*t*j) := by
  simp [table,Matrix.det_fin_three]
  linear_combination -b*c*x*r*u*w_cube

#print axioms weights
#print axioms entries
end

end ThreeCubesResearch.GridDet
