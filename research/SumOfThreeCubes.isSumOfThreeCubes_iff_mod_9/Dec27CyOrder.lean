import Dec27CySplit

/-! An order-three matrix is equivalent to the two homogeneous equations. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {θ ω : ℂ} {n a b d : ℤ} {A B C : Vec ℤ}

theorem char_shift (hθ : θ^3=n) (hω : ω^2+ω+1=0) (hL : lead n a b B≠0)
    (A C : Vec ℤ) :
    Traceless (shift θ ω a b A B C) (deviation n θ a b A B C/lead n a b B)
      (↑(defect n a b A B C)/lead n a b B) := by
  intro t
  apply mul_left_cancel₀ hL
  rw [scaled_det hθ hω hL,eval_pencil hθ hω]
  field_simp

theorem order_three (hθ : θ^3=n) (hω : ω^2+ω+1=0) (h0 : θ≠0)
    (ha : a≠0) (hb : b≠0) (hB : N n B≠0) (A C : Vec ℤ) :
    shift θ ω a b A B C ^ 3 = 1 ↔
      (triple n A B C).t=0 ∧ defect n a b A B C=0 := by
  have h' : (a:ℂ)≠0 := by exact_mod_cast ha
  have k' : (b:ℂ)≠0 := by exact_mod_cast hb
  have s' : (↑(N n B):ℂ)≠0 := by exact_mod_cast hB
  have hL : lead n a b B≠0 := by simp [lead,h',k',s']
  rw [(char_shift hθ hω hL A C).cube]
  simp [div_eq_zero_iff,hL,deviation,mul_eq_zero,h',k',h0]

#print axioms order_three

end
end ThreeCubesResearch.CycleMatrix
