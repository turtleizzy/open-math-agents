import Mathlib

/-! Two consecutive cubic exchanges, with the auxiliary coefficient included. -/
namespace ThreeCubesResearch.ICN

def wall (h d x y r : ℤ) : Prop := h * x^3 + y^3 + d = x*y*r

variable {p q h d a b x y r s : ℤ}

theorem forward (v : wall h d x y r) :
    x * (y*r - h*x^2) = y^3+d ∧
      wall (h*d) (h*d^2) y (y*r - h*x^2) ((y*r - h*x^2)*r - h*x*y^2) := by
  unfold wall at *
  constructor
  · linear_combination -v
  · linear_combination h*(d+x*(y*r-h*x^2))*v

/-- The two divisions available at a coprime pair. -/
structure Adj (p q x y : ℤ) : Prop where
  cp : IsCoprime x y
  first : y ∣ x^3 + p
  second : x ∣ y^3 + q

theorem Adj.coeff (v : Adj p q x y) : IsCoprime x q := by
  obtain ⟨t, ht⟩ := v.second
  obtain ⟨i,j,hij⟩ := v.cp.pow_right (n:=3)
  exact ⟨i+j*t,-j,by linear_combination hij-j*ht⟩

theorem Adj.trace (v : Adj p (p*h) x y) : ∃ r, wall h (p*h) x y r := by
  have e : x ∣ h*x^3 + y^3 + p*h := by
    rw [add_assoc]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _) v.second
  have f : y ∣ h*x^3 + y^3 + p*h := by
    rw [show h*x^3 + y^3 + p*h = h*(x^3+p) + y^3 by ring]
    exact dvd_add (dvd_mul_of_dvd_right v.first _) (dvd_pow_self _ (by decide : 3≠0))
  exact v.cp.mul_dvd e f

theorem Adj.backward (v : Adj q (q^2*h) x y) (e : p*h=q)
    (j : y*a=x^3+q) : Adj p q a x := by
  have cp := v.coeff.of_isCoprime_of_dvd_right
    (show q ∣ q^2*h from dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _)
  obtain ⟨i,l,u⟩ := cp
  refine ⟨⟨l*y,i-l*x^2,by linear_combination u+l*j⟩,?_,⟨y,by rw [mul_comm a,j]⟩⟩
  apply (v.cp.pow_right (n:=3)).dvd_of_dvd_mul_left
  obtain ⟨t,ht⟩ := v.second
  refine ⟨p*t+x^2*((y*a)^2+y*a*q+q^2),?_⟩
  linear_combination p*ht-q^2*e+((y*a)^2+y*a*q+q^2)*j

theorem backward_trace (v : wall h q a x r) (w : wall (q*h) (q^2*h) x y s)
    (j : y*a=x^3+q) (ha : a≠0) (hx : x≠0) (hy : y≠0) :
    q*h*a=x*s-y^2 ∧ q*r=a*s-x^2*y := by
  unfold wall at v w
  have z : q*h*a=x*s-y^2 := by
    apply mul_left_cancel₀ hy
    linear_combination w+q*h*j
  refine ⟨z,?_⟩
  apply mul_left_cancel₀ (mul_ne_zero ha hx)
  linear_combination -q*v+a^2*z-(y*a+q)*j

#print axioms forward
#print axioms Adj.backward
#print axioms Adj.trace
#print axioms backward_trace
end ThreeCubesResearch.ICN
