import Dec27CyOrbit
import Dec27UnscaledExact

/-! A rational scalar cube on every integral lift of the normalized product. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Unscaled

variable {θ ω : ℂ} {n S a b m : ℤ} {A B C : Vec ℤ}

theorem third_power (hθ : θ^3=n) (hω : ω^2+ω+1=0) (hL : lead n a b B≠0)
    (he : (triple n A B C).t=0) :
    shift θ ω a b A B C ^ 3 =
      (1-↑(defect n a b A B C)/lead n a b B) • (1:Mat) := by
  have e := (char_shift hθ hω hL A C).cayley
  rw [deviation,he,Int.cast_zero,mul_zero,zero_div,zero_smul,add_zero] at e
  rw [sub_smul,one_smul]
  exact sub_eq_iff_eq_add.mp (eq_neg_of_add_eq_zero_left e) |>.trans
    (by rw [neg_add_eq_sub])

def ratio (n S : ℤ) (A B C : Vec ℤ) :=
  1-3*(↑(error n S A B C):ℚ)/N n B

theorem rational_cube (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (p : triple n A B C=base S 1) (hB : N n B≠0) :
    shift θ ω 1 1 A B C ^ 3 = (↑(ratio n S A B C):ℂ) • (1:Mat) := by
  have hL : lead n 1 1 B ≠ 0 := by simp [lead,hB]
  rw [third_power hθ hω hL (by rw [p];rfl)]
  congr 1
  unfold defect lead ratio error
  rw [p]
  simp only [base]
  push_cast
  ring

#print axioms rational_cube

end
end ThreeCubesResearch.CycleMatrix
