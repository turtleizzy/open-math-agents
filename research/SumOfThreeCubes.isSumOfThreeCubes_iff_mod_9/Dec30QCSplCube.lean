import Dec30QCSplLattice

/-! Cubing a lattice point and dividing by the original norm factor. -/
namespace ThreeCubesResearch.QC

namespace Spl

variable {a b c d r u v l q : ℤ}

def X (a b : ℤ) := a^3-12*a*b^2-4*b^3
def Y (a b : ℤ) := 3*a^2*b+3*a*b^2-3*b^3

def U (c q x y : ℤ) := (c+q)*x+4*q*y
def V (c q x y : ℤ) := c*y-q*x

theorem norm_cube (a b : ℤ) : norm (X a b) (Y a b)=(norm a b)^3 := by
  unfold X Y norm
  ring

theorem norm_product (c q x y : ℤ) : norm (U c q x y) (V c q x y)=norm c q*norm x y := by
  unfold U V norm
  ring

theorem Lift.cube (h : Lift l q c r) (d : l ∣ a-r*b) :
    l^3 ∣ X a b-r*Y a b := by
  rw [show X a b-r*Y a b=(a-r*b)^3+b^2*(-3*a+b*r-b)*(r^2+r+4) by unfold X Y; ring]
  exact dvd_add (pow_dvd_pow_of_dvd d 3) (dvd_mul_of_dvd_right h.root _)

theorem Lift.divide (h : Lift l q c r) {x y : ℤ} (d : l^3 ∣ x-r*y) :
    l^3 ∣ U c q x y ∧ l^3 ∣ V c q x y := by
  obtain ⟨i,e⟩ := h.alpha
  obtain ⟨j,f⟩ := h.root
  obtain ⟨w,g⟩ := d
  constructor
  · refine ⟨(c+q)*w+(r*i+q*j)*y,?_⟩
    unfold U
    linear_combination (c+q)*g+r*y*e+q*y*f
  · refine ⟨i*y-q*w,?_⟩
    unfold V
    linear_combination y*e-q*g

theorem quotient (s : Data l q c) {x y : ℤ} (e : norm x y=(5*l)^3)
    (f : U c q x y=l^3*u) (g : V c q x y=l^3*v) : norm u v=625 := by
  have h := norm_product c q x y
  rw [s.eq,e,f,g] at h
  apply mul_left_cancel₀ (pow_ne_zero 6 s.pos.ne')
  unfold norm at *
  linear_combination h

#print axioms Lift.cube
#print axioms Lift.divide
#print axioms quotient

end Spl

end ThreeCubesResearch.QC
