import Mathlib

/-! A split-cubic input and the two opposite Eisenstein rotations. -/
namespace ThreeCubesResearch.ID.Opposite

variable {F : Type} [CommRing F]

theorem transfer {n m s d c : F} (h : 4*n=s^3-s*d^2+4*c^3)
    (e : m*(s^3-n-2*c^3)=3*(n+c^3)) :
    12*n=3*(m*s)^3 + m*s*((m+2)*d)^2 - 12*((m+1)*c)^3 := by
  linear_combination -m*(m+2)^2*h-4*(m^2+m+1)*e

theorem eliminate {n m s d c : F} (h : 4*n=s^3-s*d^2+4*c^3)
    (e : m*(s^3-n-2*c^3)=3*(n+c^3)) :
    (2*m+3)*s*d^2=3*(2*m+1)*s^3-12*(m+2)*n := by
  linear_combination (2*m+3)*h-4*e

theorem shifted {n m s d c : F} (h : 4*n=s^3-s*d^2+4*c^3)
    (e : m*(s^3-n-2*c^3)=3*(n+c^3)) :
    4*(m+2)*(s^3-n-2*c^3)=s*(9*s^2-d^2) := by
  linear_combination h+4*e

structure Data (n x y z : ℤ) (m s d c : ℚ) : Prop where
  source : 4*(n:ℚ)=s^3-s*d^2+4*c^3
  line : m*(s^3-n-2*c^3)=3*((n:ℚ)+c^3)
  add : m*s=(x:ℚ)+y
  sub : (m+2)*d=3*((x:ℚ)-y)
  third : -(m+1)*c=z

variable {n x y z : ℤ} {m s d c : ℚ}

theorem Data.solution (b : Data n x y z m s d c) : x^3+y^3+z^3=n := by
  have ht := transfer b.source b.line
  rw [b.add,b.sub,show (m+1)*c= -(z:ℚ) by linear_combination -b.third] at ht
  have h : (x:ℚ)^3+(y:ℚ)^3+(z:ℚ)^3=n := by linear_combination -ht/12
  exact_mod_cast h

theorem Data.norm (b : Data n x y z m s d c) :
    (s+((x:ℚ)+y))^3-(3*s+2*((x:ℚ)+y))*((x:ℚ)^2-(x:ℚ)*y+(y:ℚ)^2) =
    (n:ℚ)*(m+2)^3 := by
  have hg : (x:ℚ)^2-(x:ℚ)*y+(y:ℚ)^2=((m*s)^2+((m+2)*d)^2/3)/4 := by
    rw [b.add,b.sub]
    ring
  rw [hg,←b.add]
  linear_combination -(m+2)^2*(2*m+3)*b.source/12+(m+2)^2*b.line/3

theorem Data.monic_sum (b : Data n x y z m s d c) :
    s^3*((s+((x:ℚ)+y))^3-(3*s+2*((x:ℚ)+y))*((x:ℚ)^2-(x:ℚ)*y+(y:ℚ)^2)) =
    (n:ℚ)*(2*s+((x:ℚ)+y))^3 := by
  rw [b.norm,←b.add]
  ring

theorem Data.monic_third (b : Data n x y z m s d c) :
    c^4=2*(z:ℚ)*c^3-(s^3+2*n)*c-z*(s^3-n) := by
  linear_combination -c*b.line-(s^3-n-2*c^3)*b.third

#print axioms transfer
#print axioms eliminate
#print axioms shifted
#print axioms Data.solution
#print axioms Data.norm
#print axioms Data.monic_sum
#print axioms Data.monic_third

end ThreeCubesResearch.ID.Opposite
