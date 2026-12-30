import Dec29SwitchPinned

/-! Any vector in the two dimensional congruence lattice comes from a gradient multiple after one fixed dilation. -/
namespace ThreeCubesResearch.Switch

open Stride RootBarrier Block

variable {B : ℕ} {n D : ℤ} {A X : Vec} {c a m j : ℤ}

def Lattice (A X : Vec) (B : ℕ) (m j : ℤ) :=
  (B:ℤ)∣m*slope A X 2-j*slope A X 1

def Mark (A X : Vec) (B : ℕ) (m j z : ℤ) :=
  ∃ t : ℤ, (B:ℤ)∣coeff A 0*m-t*slope A X 1 ∧
    (B:ℤ)∣coeff A 0*j-t*slope A X 2 ∧ (B:ℤ)∣z-t*X 0^2

theorem dual {b : ℤ} (p : 0< b) (f : ∀ t : ℤ, b∣t*a → b∣t*c) :
    ∃ v : ℤ, b∣c-v*a := by
  let g : ℤ := Int.gcd b a
  obtain ⟨r,e⟩ : g∣b := Int.gcd_dvd_left b a
  have t : r≠0 := by intro h;rw [h,mul_zero] at e;omega
  have m : b∣r*a := by
    rw [e,mul_comm]
    exact mul_dvd_mul_left _ (Int.gcd_dvd_right b a)
  obtain ⟨w,z⟩ := f r m
  have y : c=g*w := by
    rw [e] at z
    apply mul_left_cancel₀ t
    linear_combination z
  have u : g=b*Int.gcdA b a+a*Int.gcdB b a := Int.gcd_eq_gcd_ab b a
  exact ⟨w*Int.gcdB b a,w*Int.gcdA b a,by rw [y,u];ring⟩

theorem mark (h : Contact n D A X B) (p : 0< B) (s : Lattice A X B m j) :
    ∃ z : ℤ, Mark A X B m j z := by
  let W := A-D • X
  let α := W 1*slope A X 1+W 2*slope A X 2
  have e : α=A 0^2*polar W X := by
    have q : polar W A=0 := h.onPlane
    unfold α RootBarrier.slope polar
    unfold polar at q
    linear_combination -(X 0)^2*q
  have a (t : ℤ) (l : (B:ℤ)∣t*α) : (B:ℤ)∣t*coeff A 0 := by
    rw [e,←mul_assoc] at l
    exact h.cut l
  obtain ⟨v,u,d⟩ := dual (by positivity) a
  obtain ⟨r,f⟩ := s
  let t := v*(m*W 1+j*W 2)
  refine ⟨t*X 0^2,t,⟨m*u+v*W 2*r,?_⟩,⟨j*u-v*W 1*r,?_⟩,by simp⟩
  · unfold α at d
    unfold t
    linear_combination m*d+v*W 2*f
  · unfold α at d
    unfold t
    linear_combination j*d-v*W 1*f

#print axioms mark

end ThreeCubesResearch.Switch
