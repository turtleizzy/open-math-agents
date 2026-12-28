import Dec28SampleDetect

/-! The visible integral coordinate is multiplied by the square of the input. -/
namespace ThreeCubesResearch.SampleHeight

open Matrix

variable {r h : W} {F : Forms} {q : T} {t : ℤ}

def weighted (r h : W) : W := fun i => r i^2*h i

theorem Cut.scale (e : Cut r F t q h) (j : Fin 3) :
    ((sample r F).adjugate *ᵥ weighted r h) (2,j) =
      t^2 * ((sample r F).adjugate *ᵥ h) (2,j) := by
  have w : weighted r h=sample r F *ᵥ pack (t • q) q 0+t^2 • h := by
    funext i
    rw [Pi.add_apply,unpack,mulVec_smul,mulVec_zero]
    simp only [weighted,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,e i]
    ring
  rw [w,mulVec_add,dual,mulVec_smul]
  simp [pack]

#print axioms Cut.scale

end ThreeCubesResearch.SampleHeight
