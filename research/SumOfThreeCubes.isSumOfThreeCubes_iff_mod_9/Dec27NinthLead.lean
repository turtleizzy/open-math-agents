import Dec27NinthBound

/-! A necessary divisibility for a monic integral quotient, even without a rational root. -/
namespace ThreeCubesResearch.Ninth
open SumOfThreeCubes

variable {a b c x y z n U V W D : ℤ}

/-- Compare coefficients of F(H+qR)-n with D(q³+Uq²+Vq+W). -/
theorem leading_content (h : F a b c=D) (u : 3*P a b c x y z=D*U)
    (v : 3*P x y z a b c=D*V) (w : F x y z-n=D*W) : D∣a*b*c*(3*n) := by
  refine ⟨A a b c x y z*V-A x y z a b c*U+3*x*y*z-3*a*b*c*W,?_⟩
  linear_combination 3*moments a b c x y z + 3*x*y*z*h -
    A x y z a b c*u + A a b c x y z*v - 3*a*b*c*w

theorem leading_bound (h : IsCoprime a b) (hn : n≠0)
    (e : F (a^2) (a*b) (b^2)=D) (u : 3*P (a^2) (a*b) (b^2) x y z=D*U)
    (v : 3*P x y z (a^2) (a*b) (b^2)=D*V) (w : F x y z-n=D*W) :
    D∣3*n ∧ a^6+b^6≤6*|n| := by
  have eq : D=ninthForm a b := by rw [←e];unfold F ninthForm;ring
  have cp : IsCoprime D (a^2*(a*b)*b^2) := eq.symm ▸ common h
  have hd := cp.dvd_of_dvd_mul_left (leading_content e u v w)
  refine ⟨hd,?_⟩
  have pp : 0<D := by rw [eq];exact positive h
  have q := Int.le_of_dvd (abs_pos.mpr (show 3*n≠0 by omega)) ((dvd_abs ..).mpr hd)
  rw [abs_mul,show |(3:ℤ)|=3 by decide] at q
  linarith [size a b]

#print axioms leading_content
#print axioms leading_bound

end ThreeCubesResearch.Ninth
