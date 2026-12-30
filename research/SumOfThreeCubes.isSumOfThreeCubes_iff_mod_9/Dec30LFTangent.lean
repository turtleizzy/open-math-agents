import Dec30LFNilpotent

/-! A dual form of degree twelve vanishes to second order on contacts. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


variable {r x y z A B C t m s : R}

theorem disc_tangent (h : r^2=0) (g : r*(x*A+y*B+z*C)=0) (s : R) :
    disc ((x^3+y^3+z^3)^2*s^3) ((s*x^2+r*A)^3) ((s*y^2+r*B)^3) ((s*z^2+r*C)^3) = 0 := by
  have a (a b : R) : (s*a^2+r*b)^3 = s^3*(a^3)^2+r*(3*s^2*a^4*b) := by
    rw [cubic_inc h]
    ring
  rw [a,a,a,mul_comm ((x^3+y^3+z^3)^2),disc_inc h,disc_squares,zero_add]
  let w := common (s^3) (x^3) (y^3) (z^3)
  obtain ⟨d,e,f⟩ := grad_three (s^3) (x^3) (y^3) (z^3)
  linear_combination
    (3*r*s^2*x*A)*d + (3*r*s^2*y*B)*e + (3*r*s^2*z*C)*f + (3*s^2*w)*g

def dual (n a x y z : R) := disc (a^3) (n*x^3) (n*y^3) (n*z^3)

theorem disc_contact (h : r^2=0) (m₀ : m=x^3+y^3+z^3)
    (a : m*A=t*x^2+r*s)
    {u v : R} (b : m*B=t*y^2+r*u) (c : m*C=t*z^2+r*v)
    (l : A*x+B*y+C*z=t) :
    m^8*dual m t A B C=0 := by
  have d : r*(x*s+y*u+z*v)=0 := by
    linear_combination m*l - x*a - y*b - z*c + t*m₀
  rw [dual,show m^8=(m^2)^4 by ring,←disc_scale]
  have e (p : R) : m^2*(m*p^3)=(m*p)^3 := by ring
  rw [e,e,e,a,b,c,m₀]
  exact disc_tangent h d t

#print axioms disc_tangent
#print axioms disc_contact

end
end ThreeCubesResearch.LF
