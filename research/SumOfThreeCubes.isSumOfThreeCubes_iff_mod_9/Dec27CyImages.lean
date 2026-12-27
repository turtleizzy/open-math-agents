import Dec27TriCriterion
import Mathlib

/-! Complex entries for an integer vector in a pure cubic order. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

def atRoot (θ : ℂ) (A : Vec ℤ) : ℂ := A.r+A.s*θ+A.t*θ^2

variable {θ ω : ℂ} {n a b : ℤ} {A B C : Vec ℤ}

theorem image_mul (hθ : θ^3=n) (A B : Vec ℤ) :
    atRoot θ (mul n A B)=atRoot θ A*atRoot θ B := by
  unfold atRoot mul
  push_cast
  rw [←hθ]
  ring

theorem image_prod (hθ : θ^3=n) (A B C : Vec ℤ) :
    atRoot θ (triple n A B C) = atRoot θ A * atRoot θ B * atRoot θ C := by
  rw [triple,image_mul hθ,image_mul hθ]

theorem cube (hω : ω^2+ω+1=0) : ω^3=1 := by
  linear_combination (ω-1)*hω

theorem fourth (hω : ω^2+ω+1=0) : (ω^2)^2=ω := by
  linear_combination ω*(cube hω)

theorem next (hθ : θ^3=n) (hω : ω^2+ω+1=0) : (θ*ω)^3=n := by
  rw [mul_pow,hθ,cube hω,mul_one]

theorem prev (hθ : θ^3=n) (hω : ω^2+ω+1=0) : (θ*ω^2)^3=n := by
  rw [mul_pow,hθ,←pow_mul,show 2*3=3*2 by decide,pow_mul,cube hω,one_pow,mul_one]

theorem images (hθ : θ^3=n) (hω : ω^2+ω+1=0) (A : Vec ℤ) :
    (↑(N n A):ℂ)=atRoot θ A * atRoot (θ*ω) A * atRoot (θ*ω^2) A := by
  unfold N atRoot
  push_cast
  rw [←hθ,mul_pow θ ω 2,mul_pow θ (ω^2) 2,fourth hω,
    show ω^2= -ω-1 by linear_combination hω]
  linear_combination ((A.r:ℂ)+θ*A.s+θ^2*A.t)*(θ*A.s-θ^2*A.t)^2*hω

#print axioms images

end
end ThreeCubesResearch.CycleMatrix
