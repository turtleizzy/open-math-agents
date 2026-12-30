import Mathlib

/-! Combining the two independent lower bounds for the sum of the degrees. -/
namespace ThreeCubesResearch.IX.Upper

variable {W G G' g g' z z' H x I i A B F Q Δ σ ρ : ℝ}

/-- The two degree bounds use the contents z,z' with opposite signs
after inserting the bounds on g,g'. -/
theorem combine
    (hw : 2 ≤ W) (hw' : W ≤ 3)
    (hρ : 1/2 ≤ ρ) (hρ' : ρ ≤ 2/3)
    (hi : i ≤ 1/2) (hσ : σ ≤ Δ)
    (hz : 0 ≤ z) (hz' : 0 ≤ z')
    (hg : G+z ≤ g) (hg' : G'+H+z' ≤ g')
    (h0 : A-W*(z+z')+g+g'-z-z' ≤ Q)
    (h1 : W*(B+g+g'+σ) ≤ Q)
    (hq : Q ≤ F-g-(1-2*i)*g'+(3+W/2)*σ) :
    0 ≤ F-A-2*G-(2-2*i)*G'+ρ*(A+G+G'-W*(B+G+G'))+
        (3+W/2-ρ*W)*Δ-(2-2*i+ρ*(W-1))*H := by
  have hw0 : 0 ≤ W := by linarith only [hw]
  have hA : A+G+G'+H-W*(z+z') ≤ Q := by linarith only [h0,hg,hg']
  have hB : W*(B+G+G'+H+σ)+W*(z+z') ≤ Q := by
    linarith only [h1,mul_le_mul_of_nonneg_left hg hw0,
      mul_le_mul_of_nonneg_left hg' hw0]
  have hF : Q ≤ F-G-(1-2*i)*(G'+H)+(3+W/2)*σ := by
    linarith only [hq,hg,hz,mul_le_mul_of_nonneg_left
      (show G'+H ≤ g' by linarith only [hg',hz']) (show 0 ≤ 1-2*i by linarith only [hi])]
  have hC : 0 ≤ 3+W/2-ρ*W := by
    linarith only [hw',mul_le_mul_of_nonneg_right hρ' hw0]
  linarith only [hF,mul_le_mul_of_nonneg_left hA (show 0 ≤ 1-ρ by linarith only [hρ']),
    mul_le_mul_of_nonneg_left hB (show 0 ≤ ρ by linarith only [hρ]),
    mul_le_mul_of_nonneg_left hσ hC,
    mul_nonneg (show 0 ≤ 2*ρ-1 by linarith only [hρ]) (mul_nonneg hw0 (add_nonneg hz hz'))]

/-- The degree price of d can be paid for by the other height losses.
Keep part of the extra gain in the second external order. -/
theorem costs {d h c r : ℝ}
    (hw : 2 ≤ W) (hρ : 1/2 ≤ ρ) (hi : i ≤ 1/2) (hx : 0 ≤ x)
    (hd : d ≤ (2*W+1)*x+h+c+r)
    (hH : H=max 0 (I-r)) :
    (1+2*ρ*(W-1)+x-3*i)*d-(2-2*i+ρ*(W-1))*H ≤
      (1+2*ρ*(W-1)+x-3*i)*((2*W+1)*x+h+c+r)
          -(2-2*i+ρ*(W-1)-1/10)*(I-r) := by
  have hM : 1/2 ≤ ρ*(W-1) := by
    linarith only [hw,mul_le_mul_of_nonneg_right hρ (show 0 ≤ W-1 by linarith only [hw])]
  rw [hH]
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ 1+2*ρ*(W-1)+x-3*i by
    linarith only [hi,hx,hM]),le_max_left (0:ℝ) (I-r),
    mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (I-r))
      (show 0 ≤ 2-2*i+ρ*(W-1)-1/10 by linarith only [hi,hM])]

#print axioms combine
#print axioms costs

end ThreeCubesResearch.IX.Upper
