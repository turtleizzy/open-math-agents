import Dec28EBTanThree
import Dec28EBTanPrimitive

/-! At a primitive lifted center the pair sum is automatically a unit at three. -/
namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra CubicPath

variable {n : ℤ} {P D : Point ℤ} {A : Vec ℤ} {B : Vec Eis}

theorem Project.imag_three (h : Project n A B P) : 3∣P 1 := by
  have u := imag_multiple n B
  rw [h.col] at u
  exact u

theorem Project.all_three (h : Project n A B P) (s : 3∣S P) :
    3∣P 0 ∧ 3∣P 1 ∧ 3∣P 2 ∧ 3∣P 3 := by
  have t := h.imag_three
  have j : 3∣P 0 := by unfold S at s;omega
  have x : 3∣N n A := h.balance.symm ▸ s
  have y : 3∣N n (factor n B) := by
    change 3∣N n (NormGrid.R n B)
    rw [norm_R,h.col,norm_formula]
    change 3∣P 0^2-P 0*P 1+P 1^2
    rw [sq,sq]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_left j _) (dvd_mul_of_dvd_left j _))
      (dvd_mul_of_dvd_left t _)
  have w := product_three x y (by rw [h.row];rfl)
  rw [h.row] at w
  exact ⟨j,t,dvd_neg.mp w.1,w.2⟩

theorem Project.unit_three (h : Project n A B P)
    (g : content3 (P 0) (P 1) (P 2)=1) : ¬3∣S P := by
  intro s
  obtain ⟨a,b,c,_⟩ := h.all_three s
  have gcd3 {x y : ℤ} (h : 3∣x) (j : 3∣y) : 3∣(Int.gcd x y:ℤ) := by
    rw [Int.gcd_eq_gcd_ab]
    exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left j _)
  have t : 3∣content3 (P 0) (P 1) (P 2) := gcd3 (gcd3 a b) c
  omega

/-- Every integral tangent of a spatially primitive lifted point
gives another integral lift at the usual homogeneous scale. -/
theorem tangent_all (h : Project n A B P) (m : mix n P D=0)
    (g : content3 (P 0) (P 1) (P 2)=1) :
    ∃ X Y, Project n X Y (move n P D) :=
  tangent_primitive h (h.unit_three g) m g

#print axioms Project.all_three
#print axioms tangent_all

end ThreeCubesResearch.FixedGrid
