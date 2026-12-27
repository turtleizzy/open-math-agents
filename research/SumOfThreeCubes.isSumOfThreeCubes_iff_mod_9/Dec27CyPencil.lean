import Dec27CyChar

/-! A determinant pencil with a cyclic shift for its slope. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {θ ω : ℂ} {n a b : ℤ} {A B C : Vec ℤ}

def pencil (θ ω : ℂ) (a b : ℤ) (A B C : Vec ℤ) (t : ℂ) : Mat :=
  row θ ω ((2+t)/3) (2+t*ω) (2+t*ω^2) a b A B C

def slope (θ ω : ℂ) (a b : ℤ) (B : Vec ℤ) : Mat :=
  !![0,0,a*ω*atRoot (θ*ω) B;
    b*ω^2*atRoot (θ*ω^2) B,0,0;
    0,a*atRoot θ B/3,0]

def lead (n a b : ℤ) (B : Vec ℤ) : ℂ := (a:ℂ)^2*b*N n B/3

def shift (θ ω : ℂ) (a b : ℤ) (A B C : Vec ℤ) : Mat :=
  -((slope θ ω a b B)⁻¹ * pencil θ ω a b A B C 0)

theorem slope_det (hθ : θ^3=n) (hω : ω^2+ω+1=0) (a b : ℤ) (B : Vec ℤ) :
    (slope θ ω a b B).det=lead n a b B := by
  rw [Matrix.det_fin_three,lead,images hθ hω]
  simp [slope]
  linear_combination (a:ℂ)^2*b*atRoot θ B*atRoot (θ*ω) B*atRoot (θ*ω^2) B*(cube hω)/3

theorem at_parameter (θ ω : ℂ) (a b : ℤ) (A B C : Vec ℤ) (t : ℂ) :
    pencil θ ω a b A B C t = t • slope θ ω a b B + pencil θ ω a b A B C 0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [pencil,row,slope] <;> ring

theorem scaled_det (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hL : lead n a b B≠0) (A C : Vec ℤ) (t : ℂ) :
    lead n a b B*(t • (1:Mat)-shift θ ω a b A B C).det =
      (pencil θ ω a b A B C t).det := by
  have e : IsUnit (slope θ ω a b B).det :=
    isUnit_iff_ne_zero.mpr (by rwa [slope_det hθ hω])
  rw [← slope_det hθ hω,← Matrix.det_mul,shift,sub_neg_eq_add,mul_add,mul_smul_comm,
    mul_one,← mul_assoc,Matrix.mul_nonsing_inv _ e,one_mul,← at_parameter]

#print axioms scaled_det

end
end ThreeCubesResearch.CycleMatrix
