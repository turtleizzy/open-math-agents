import Dec29StrideVector

/-! An integral factorization at a rational double intersection. -/

namespace ThreeCubesResearch.FR
open Stride
set_option maxHeartbeats 700000

variable {α β γ δ D u c d n : ℤ} {A E N : Vec}

structure Coefficients (α β γ δ D u c d : ℤ) : Prop where
  top : α = D^2*c
  upper : β = D^2*d-2*u*D*c
  lower : γ = u^2*c-2*u*D*d
  bottom : δ = u^2*d

theorem split_coefficients (h : IsCoprime u D) (z : u ≠ 0) (e : D ≠ 0)
    (a : u^3*α+u^2*D*β+u*D^2*γ+D^3*δ = 0)
    (b : 3*u^2*α+2*u*D*β+D^2*γ = 0) :
    ∃ c d, Coefficients α β γ δ D u c d := by
  have f : u^3*α = D^2*(u*γ+2*D*δ) := by linear_combination u*b-2*a
  have g : D^3*δ = u^2*(2*u*α+D*β) := by linear_combination a-u*b
  obtain ⟨c,i⟩ : D^2 ∣ α :=
    (h.symm.pow (m:=2) (n:=3)).dvd_of_dvd_mul_left (by rw [f]; exact dvd_mul_right _ _)
  obtain ⟨d,j⟩ : u^2 ∣ δ :=
    (h.pow (m:=2) (n:=3)).dvd_of_dvd_mul_left (by rw [g]; exact dvd_mul_right _ _)
  refine ⟨c,d,i,?_,?_,j⟩
  · apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 z) e)
    linear_combination D^3*j-2*u^3*i-g
  apply mul_left_cancel₀ (mul_ne_zero z (pow_ne_zero 2 e))
  linear_combination u^3*i-2*D^3*j-f

abbrev Pieces (n D u c d : ℤ) (E N : Vec) :=
  Coefficients (cube N) (3*polar E N) (3*polar N E) (cube E-n) D u c d

theorem split_line (h : IsCoprime u D) (z : u ≠ 0) (e : D ≠ 0)
    (g : A = u • N + D • E) (f : cube A = n*D^3) (t : polar N A = 0) :
    ∃ c d, Pieces n D u c d E N := by
  rw [g] at f t
  simp only [cube,polar,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at f t
  apply split_coefficients h z e
  · unfold cube polar
    linear_combination f
  unfold cube polar
  linear_combination 3*t

theorem Pieces.factor (h : Pieces n D u c d E N) (x y : ℤ) :
    cube (x • N + y • E)-n*y^3 = (D*x-u*y)^2*(c*x+d*y) := by
  rw [show cube (x • N + y • E)-n*y^3 = x^3*cube N+x^2*y*(3*polar E N)
      +x*y^2*(3*polar N E)+y^3*(cube E-n) by simp [cube,polar]; ring,
    h.top,h.upper,h.lower,h.bottom]
  ring

#print axioms split_line
#print axioms Pieces.factor
end ThreeCubesResearch.FR
