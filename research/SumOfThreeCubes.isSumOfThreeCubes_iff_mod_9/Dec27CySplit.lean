import Dec27CyPencil

/-! The pencil cancels one Fourier coefficient identically and keeps the other one linear. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {θ ω c u v t : ℂ} {n a b : ℤ} {A B C : Vec ℤ}

def deviation (n : ℤ) (θ : ℂ) (a b : ℤ) (A B C : Vec ℤ) : ℂ :=
  -3*(a:ℂ)*b*θ^2*(triple n A B C).t

theorem general (hθ : θ^3=n) (hω : ω^2+ω+1=0) (hs : 3*c+u+v=6)
    (hp : 3*c*u*v=8+t^3) (hx : linear c u v ω=0) (hy : linear c v u ω=3*t)
    (a b : ℤ) (A B C : Vec ℤ) :
    (row θ ω c u v a b A B C).det =
      lead n a b B*(t^3-1)+deviation n θ a b A B C*t+defect n a b A B C := by
  have h := weighted (θ:=θ) hω hs (triple n A B C)
  rw [image_prod hθ,image_prod (next hθ hω),image_prod (prev hθ hω),hx,hy] at h
  unfold defect deviation lead
  push_cast
  rw [images hθ hω,images hθ hω,images hθ hω,Matrix.det_fin_three]
  simp [row]
  linear_combination -(a:ℂ)*b*h+
    (a:ℂ)^2*b*atRoot θ B*atRoot (θ*ω) B*atRoot (θ*ω^2) B*hp/3

theorem eval_pencil (hθ : θ^3=n) (hω : ω^2+ω+1=0) (a b : ℤ) (A B C : Vec ℤ)
    (t : ℂ) :
    (pencil θ ω a b A B C t).det =
      lead n a b B*(t^3-1)+deviation n θ a b A B C*t+defect n a b A B C := by
  apply general hθ hω
  · linear_combination t*hω
  · linear_combination (2+t)*2*t*hω+(2+t)*t^2*(cube hω)
  · unfold linear
    linear_combination (2+t)*hω+t*(fourth hω)
  unfold linear
  linear_combination 2*hω+2*t*(cube hω)

#print axioms eval_pencil

end
end ThreeCubesResearch.CycleMatrix
