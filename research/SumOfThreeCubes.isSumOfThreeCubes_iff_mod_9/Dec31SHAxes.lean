import Dec31SHPole
import Dec30LGMain
import Dec29QuadLiftShort

/-! Two small tests span the two rational components of a gradient written in a quadratic extension. -/
namespace ThreeCubesResearch.Shared

set_option maxHeartbeats 800000
noncomputable section

variable {p w s k j : ℕ} {a b c d x y z n u v m : ℤ}


open Stride FX.Mesh DyadicCount Finset
open scoped Classical

variable {T : ℕ → Vec} {A B X Y Z V W : Vec} {D R S C K H δ t : ℤ}
  {q m₀ h u₀ r L : ℕ} {I : Finset ℕ}


def Anisotropic (δ : ℤ) :=
  ∀ a b : ℤ, (a≠0 ∨ b≠0) → a*(δ*a)-b*b≠0

def cost (δ : ℤ) (A B : Vec) := sz A+(1+|δ|)*sz B

theorem cost_nonneg (δ : ℤ) (A B : Vec) : 0 ≤ cost δ A B := by
  unfold cost
  have := sz_nonneg A
  have := sz_nonneg B
  positivity

theorem cost_bounds (i : |a| ≤ R) (j : |b| ≤ R) :
    sz (a • A+b • B) ≤ R*cost δ A B ∧ sz (b • A+(δ*a) • B) ≤ R*cost δ A B := by
  have r := (abs_nonneg _).trans i
  have f := sz_nonneg A
  have g := sz_nonneg B
  have sa := mul_le_mul_of_nonneg_right i f
  have sb := mul_le_mul_of_nonneg_right j g
  have sc := mul_le_mul_of_nonneg_right j f
  have sd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left i (abs_nonneg δ)) g
  unfold cost
  constructor
  · apply (add_sz _ _).trans
    rw [sc_sz,sc_sz]
    linarith only [sa,sb,mul_nonneg (mul_nonneg r (abs_nonneg δ)) g]
  apply (add_sz _ _).trans
  rw [sc_sz,sc_sz,abs_mul]
  linarith only [sc,sd,mul_nonneg r g]

theorem move (v : Seven.parallel q (A+t • B) X) (u : (q:ℤ) ∣ b-t*a) :
    Seven.parallel q (a • A+b • B) X := by
  obtain ⟨c,f⟩ := v
  refine ⟨a*c,fun i => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at f ⊢
  rw [show a*A i+b*B i-a*c*X i^2 =
    a*(A i+t*B i-c*X i^2)+(b-t*a)*B i by ring]
  exact dvd_add (dvd_mul_of_dvd_right (f i) _) (dvd_mul_of_dvd_left u _)

theorem invert (ne : a*(δ*a)-b*b≠0)
    (m : dot (a • A+b • B) X=dot (a • A+b • B) Y)
    (l : dot (b • A+(δ*a) • B) X=dot (b • A+(δ*a) • B) Y) :
    dot A X=dot A Y ∧ dot B X=dot B Y := by
  rw [SCrit.dot_add,SCrit.dot_sc,SCrit.dot_add,SCrit.dot_sc] at m l
  constructor
  · apply mul_left_cancel₀ ne
    linear_combination δ*a*m-b*l
  apply mul_left_cancel₀ ne
  linear_combination a*l-b*m

#print axioms move
#print axioms invert

end
end ThreeCubesResearch.Shared
