import Dec29BlockCoefficient

/-! Eliminating a second contact from the error on the tangent plane. -/
namespace ThreeCubesResearch.Block

open Stride

variable {l D n : ℤ} {U W X : Vec} {M : ℕ}

theorem polar_identity (D n : ℤ) (U X W : Vec) (e : W=U-D • X)
    (q : cube U=n*D^3) (g : polar W U=0) :
    polar U W=D^2*polar W X+D^3*(cube X-n) ∧
    cube W=3*D^2*polar W X+2*D^3*(cube X-n) := by
  subst W
  simp only [polar,cube,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
  constructor
  · linear_combination 2*g-q
  · linear_combination 3*g-2*q

theorem eliminate (e : W=U-D • X) (q : cube U=n*D^3) (g : polar W U=0)
    (v : (M:ℤ) ∣ cube X-n) (d : (M:ℤ) ∣ l*polar W X) (i : Fin 3) :
    (M:ℤ) ∣ l*coeff U i * W i^5 := by
  obtain ⟨a,b⟩ := polar_identity D n U X W e q g
  refine coordinate (by simp [g]) ?_ ?_ i
  · rw [a, mul_add,mul_left_comm l (D^2)]
    exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right v _) _)
  · rw [b,mul_add,mul_left_comm l (3*D^2)]
    exact dvd_add (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right v _) _)

#print axioms polar_identity
#print axioms eliminate

end ThreeCubesResearch.Block
