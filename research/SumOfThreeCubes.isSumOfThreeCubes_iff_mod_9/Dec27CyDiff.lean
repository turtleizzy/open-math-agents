import Dec27CyEven

/-! Finite differences of a three by three determinant along a line. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {r : ℝ} {n a b : ℤ} {A B C : Vec ℤ}

theorem at_add (t : ℂ) (A U : Vec ℤ) : atRoot t (add A U)=atRoot t A+atRoot t U := by
  simp only [atRoot,add]
  push_cast
  ring

theorem at_sub (t : ℂ) (A U : Vec ℤ) : atRoot t (sub A U)=atRoot t A-atRoot t U := by
  simp only [atRoot,sub]
  push_cast
  ring

theorem form_add (r : ℝ) (a b : ℤ) (A B C U V W : Vec ℤ) :
    form r a b A B C + form r a b U V W =
      form r a b (add A U) (add B V) (add C W) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [form,row,at_add,mul_add]

theorem form_sub (r : ℝ) (a b : ℤ) (A B C U V W : Vec ℤ) :
    form r a b A B C - form r a b U V W =
      form r a b (sub A U) (sub B V) (sub C W) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [form,row,at_sub,mul_sub]

def Affine (H K : Mat) : Prop := ∃ d : ℂ, ∀ t : ℂ, (H+t • K).det=H.det+t*d

theorem third_diff (H K : Mat) :
    (H+(2:ℂ) • K).det-3*(H+K).det+3*H.det-(H-K).det=6*K.det := by
  simp only [Matrix.det_fin_three,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem Affine.coeff {H K : Mat} (ha : Affine H K) :
    K.det=0 ∧ (H+K).det+(H-K).det-2*H.det=0 := by
  obtain ⟨d,h⟩ := ha
  have h1 := h 1
  have hm := h (-1)
  simp only [one_smul,one_mul] at h1
  simp only [neg_smul,one_smul,←sub_eq_add_neg,neg_mul,one_mul] at hm
  constructor
  · linear_combination (h 2-3*h1-hm-third_diff H K)/6
  linear_combination h1+hm

#print axioms Affine.coeff

end
end ThreeCubesResearch.CycleMatrix
