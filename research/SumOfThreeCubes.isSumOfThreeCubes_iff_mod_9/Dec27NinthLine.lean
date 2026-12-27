import Dec27NinthTest

/-! At an integral conjugate pair, the content of the remaining factor divides three times the level and the product of the direction coordinates. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

def F (a b c : ℤ) := a^3+b^3+c^3
def P (a b c x y z : ℤ) := a^2*x+b^2*y+c^2*z
def A (a b c x y z : ℤ) := b*c*x+a*c*y+a*b*z

/-- The three fractions x/a, y/b and z/c satisfy the same monic cubic
when the denominators are nonzero. The cleared identity also holds on the axes. -/
theorem moments (a b c x y z : ℤ) :
    a*b*c*F x y z =
      A a b c x y z * P x y z a b c - A x y z a b c * P a b c x y z +
        x*y*z*F a b c := by
  unfold A F P
  ring

/-- The polynomial on the line is (D t + l) times a monic integral quadratic. -/
structure Line (n a b c x y z D l s u : ℤ) : Prop where
  lead : F a b c=D
  second : 3*P a b c x y z=D*s+l
  first : 3*P x y z a b c=D*u+l*s
  base : F x y z-n=l*u

variable {n a b c x y z D l s u : ℤ}

theorem Line.factor (h : Line n a b c x y z D l s u) (t : ℤ) :
    F (x+t*a) (y+t*b) (z+t*c)-n=(D*t+l)*(t^2+s*t+u) := by
  have e := h.lead
  have f := h.second
  have g := h.first
  have i := h.base
  unfold P F at *
  linear_combination t^3*e+t^2*f+t*g+i

theorem Line.balance (h : Line n a b c x y z D l s u) :
    a*b*c*(3*n)=D*(A a b c x y z*u-A x y z a b c*s+3*x*y*z)+
      l*(A a b c x y z*s-A x y z a b c-3*a*b*c*u) := by
  linear_combination 3*moments a b c x y z + 3*x*y*z*h.lead -
    A x y z a b c*h.second + A a b c x y z*h.first - 3*a*b*c*h.base

theorem Line.content (h : Line n a b c x y z D l s u) {g : ℤ} (hg : g∣D) (hl : g∣l) :
    g∣a*b*c*(3*n) := by
  rw [h.balance]
  exact dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_left hl _)

theorem Line.return (h : Line n a b c x y z D l s u) (hd : D∣l) :
    IsSumOfThreeCubes n := by
  obtain ⟨t,ht⟩ := hd
  have e := h.factor (-t)
  rw [ht,show D*(-t)+D*t=0 by ring,zero_mul] at e
  exact ⟨_,_,_,(sub_eq_zero.mp e).symm⟩

#print axioms Line.factor
#print axioms Line.content
#print axioms Line.return

end ThreeCubesResearch.Ninth
