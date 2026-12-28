import Dec27IDGeneralPolar
import Mathlib.Data.Int.Associated

/-! Allowing a rational translation and scalar still restricts the square
class of a source with all three denominators equal. -/
namespace ThreeCubesResearch.ID.Translate

structure Contact (n D a b c x y z e f : ℤ) : Prop where
  source : a^3+b^3+c^3=n*D^3
  target : x^3+y^3+z^3=n
  first : 3*f*(x*a^2+y*b^2+z*c^2)=n*D^2*(f+2*e)
  second : 3*f^2*(x^2*a+y^2*b+z^2*c)=n*D*(f^2+e*f+e^2)

variable {n D a b c x y z e f : ℤ}

theorem Contact.product (h : Contact n D a b c x y z e f) (hn : n≠0) :
    D ∣ 3*f^2*(a*b*c) := by
  refine ⟨3*f^2*D^2*(x*y*z)+(f^2+e*f+e^2)*(x*b*c+y*a*c+z*a*b)
    -D*f*(f+2*e)*(a*y*z+b*x*z+c*x*y),?_⟩
  apply mul_left_cancel₀ hn
  linear_combination 3*f^2*(x*y*z)*h.source - 3*f^2*(a*b*c)*h.target +
    (x*b*c+y*a*c+z*a*b)*h.second - f*(a*y*z+b*x*z+c*x*y)*h.first

theorem Contact.scalar (h : Contact n D a b c x y z e f) (hc : IsCoprime e f) :
    f^2∣n*D := by
  have h' : IsCoprime f (f^2+e*f+e^2) := by
    rw [show f^2+e*f+e^2=e^2+f*(f+e) by ring]
    exact hc.symm.pow_right.add_mul_left_right _
  apply (show IsCoprime (f^2) (f^2+e*f+e^2) from h'.pow_left).dvd_of_dvd_mul_right
  exact ⟨3*(x^2*a+y^2*b+z^2*c),by linear_combination -h.second⟩

theorem Contact.squareclass (h : Contact n D a b c x y z e f)
    (hn : n≠0) (hd : D≠0) (hc : IsCoprime e f) (hu : IsCoprime D (a*b*c)) :
    ∃ j : ℤ, j∣3*n ∧ 3*f^2=D*j := by
  obtain ⟨j,hj⟩ := hu.dvd_of_dvd_mul_right (h.product hn)
  obtain ⟨l,hl⟩ := h.scalar hc
  refine ⟨j,⟨l,?_⟩,hj⟩
  apply mul_left_cancel₀ hd
  linear_combination 3*hl+l*hj

theorem square {m t : ℤ} (hd : D≠0) (h : D∣t^2) (he : t^2∣m*D)
    (hc : IsCoprime D m) : ∃ r : ℤ, D=r^2 ∨ D= -(r^2) := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨l,hl⟩ := he
  have hv : j∣m := by
    refine ⟨l,?_⟩
    apply mul_left_cancel₀ hd
    linear_combination hl+l*hj
  have hco := hc.of_isCoprime_of_dvd_right hv
  have hg := hco.isUnit_of_dvd' (gcd_dvd_left D j) (gcd_dvd_right D j)
  obtain ⟨r,hr⟩ := exists_associated_pow_of_mul_eq_pow hg hj.symm
  exact ⟨r,Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_iff_associated.mpr hr.symm)⟩

theorem Contact.square (h : Contact n D a b c x y z e f)
    (hn : n≠0) (hd : D≠0) (hc : IsCoprime e f) (hu : IsCoprime D (a*b*c))
    (hD : IsCoprime D (3*n)) : ∃ r : ℤ, D=r^2 ∨ D= -(r^2) := by
  have h₃ : IsCoprime D 3 := hD.of_mul_right_left
  have hs : D∣f^2 := h₃.dvd_of_dvd_mul_left (hu.dvd_of_dvd_mul_right (h.product hn))
  exact Translate.square hd hs (h.scalar hc) hD.of_mul_right_right

#print axioms Contact.product
#print axioms Contact.scalar
#print axioms Contact.squareclass
#print axioms Contact.square

end ThreeCubesResearch.ID.Translate
