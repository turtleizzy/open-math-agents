import Dec27CyImages

/-! A determinant combining the trace and both coefficients of the product. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

def row (θ ω c u v : ℂ) (a b : ℤ) (A B C : Vec ℤ) : Mat :=
  !![atRoot θ C, a*atRoot (θ*ω^2) A, a*u*atRoot (θ*ω) B;
    b*v*atRoot (θ*ω^2) B, atRoot (θ*ω) C, 3*b*atRoot θ A;
    b*atRoot (θ*ω) A, c*a*atRoot θ B, atRoot (θ*ω^2) C]

def linear (c u v ω : ℂ) := 3*c+u*ω+v*ω^2

variable {θ ω : ℂ} {n a b : ℤ} {A B C : Vec ℤ}
variable {c u v : ℂ}

theorem weighted (hω : ω^2+ω+1=0)
    (hs : 3*c+u+v=6) (D : Vec ℤ) :
    3*c*atRoot θ D+u*atRoot (θ*ω) D+v*atRoot (θ*ω^2) D =
      6*D.r + linear c u v ω*θ*D.s + linear c v u ω*θ^2*D.t := by
  unfold atRoot linear
  rw [mul_pow θ ω 2,mul_pow θ (ω^2) 2,fourth hω]
  linear_combination D.r*hs

theorem determinant (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hs : 3*c+u+v=6) (hp : c*u*v=3) (a b : ℤ) (A B C : Vec ℤ) :
    (row θ ω c u v a b A B C).det =
      ↑(defect n a b A B C)-(a:ℂ)*b*(linear c u v ω*θ*(triple n A B C).s+
        linear c v u ω*θ^2*(triple n A B C).t) := by
  have h := weighted (θ:=θ) hω hs (triple n A B C)
  rw [image_prod hθ,image_prod (next hθ hω),image_prod (prev hθ hω)] at h
  unfold defect
  push_cast
  rw [images hθ hω,images hθ hω,images hθ hω,Matrix.det_fin_three]
  simp [row]
  linear_combination -(a:ℂ)*b*h+(a:ℂ)^2*b*atRoot θ B*atRoot (θ*ω) B*atRoot (θ*ω^2) B*hp

#print axioms determinant

end
end ThreeCubesResearch.CycleMatrix
