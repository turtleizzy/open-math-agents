import Dec27ReciprocalDivisors

/-! A second norm and its relation to the common numerator of a reciprocal match. -/
namespace ThreeCubesResearch.ReciprocalPlane.CommonNumerator
open Compression

section
variable {K : Type*} [CommRing K]

def phi (d n c v : K) := n*c^3+d*v^3

theorem auxiliary_norm (d r g a c : K) :
    phi d (norm d r (g*c) (g*a)) c (V r g a c) =
      norm d (c*r) (a*r) (g*a*c) := by
  unfold phi norm V
  ring

theorem alternate_norm (d r g a c : K) :
    norm d r (g*c) (g*a)*r^3-(adj d r g a c)^3 =
      d*g^3*phi d (norm d r (g*c) (g*a)) c (V r g a c) := by
  unfold phi norm V adj
  ring

theorem unit_norm (d r g a c t : K) (ht : t^3=d) :
    (r+g*c*t+g*a*t^2)^3-norm d r (g*c) (g*a) =
      3*g*t*(r+g*c*t+g*a*t^2)*(c*r+a*r*t+g*a*c*t^2) := by
  subst d
  unfold norm
  ring

theorem first_cube {d w b A C a c u v H₀ Z : K}
    (hc : w^3+C^3=d*(c*b)^3) (ha : w^3+A^3=d^2*(a*b)^3)
    (hz : c^2*u*A+d*a^2*v*C = -H₀*w*Z) :
    d^2*(a*c*b)^3*(c^3*u^3+d^2*a^3*v^3) =
      w^3*(c^6*u^3+d^3*a^6*v^3-H₀^3*Z^3) +
        3*d*a^2*c^2*u*v*A*C*H₀*w*Z := by
  let x := c^2*u*A
  let y := d*a^2*v*C
  have he : x+y = -H₀*w*Z := hz
  have hh : x^3+y^3 = -(H₀*w*Z)^3 + 3*x*y*H₀*w*Z := by
    linear_combination (x^2-x*y+y^2-(x+y)*H₀*w*Z+(H₀*w*Z)^2)*he
  unfold x y at hh
  linear_combination hh-(c^2*u)^3*ha-(d*a^2*v)^3*hc

end

variable {d r g a c u v n p q f w b A C Z : ℤ}

theorem equation (hh : H a c d ≠ 0) (hu : u^3+d*v^3=n*H a c d)
    (hc : w^3+C^3=d*(c*b)^3) (ha : w^3+A^3=d^2*(a*b)^3)
    (hz : c^2*u*A+d*a^2*v*C = -H a c d*w*Z) :
    d^2*(a*c*b)^3*phi d n c v =
      w^3*(n*c^6+d*v^3*(d*a^3+c^3)-H a c d^2*Z^3) +
        3*d*a^2*c^2*u*v*A*C*w*Z := by
  have h := first_cube hc ha hz
  apply mul_left_cancel₀ hh
  unfold H phi at *
  linear_combination h+(w^3*c^6-d^2*(a*c*b)^3*c^3)*hu

theorem match_data (h : test d r (g*c) (g*a) p q f w) :
    let G := f+p*H (g*a) (g*c) d
    w^3+f^3=d*(c*(g*q))^3 ∧ w^3+G^3=d^2*(a*(g*q))^3 ∧
    ∃ Z : ℤ, c^2*U d r g a c*G+d*a^2*V r g a c*f = -H a c d*w*Z := by
  intro G
  obtain ⟨_,_,hk,hf,_,⟨Z,hZ⟩⟩ := h
  refine ⟨by linear_combination hf,?_,Z,?_⟩
  · unfold G
    unfold K J at hk
    unfold H at hk ⊢
    linear_combination hf+(d*(g*a)^3-(g*c)^3)*hk
  · unfold G H U V
    unfold right U at hZ
    linear_combination -(d*a^3-c^3)*hZ

#print axioms auxiliary_norm
#print axioms alternate_norm
#print axioms unit_norm
#print axioms equation
#print axioms match_data
end ThreeCubesResearch.ReciprocalPlane.CommonNumerator
