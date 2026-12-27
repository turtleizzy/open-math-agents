import Dec27BinarySolution

/-! Reduce the square test to a quadratic form on the second row. -/
namespace ThreeCubesResearch.BinaryFamily

section
variable {α : Type*} [CommRing α]

def k (t : α) := t^3+4
def Q (p q t : α) := (4*p-t^2*q)^2+16*t*(t*p+q)^2
def delta (n x y p q U z t : α) :=
  n*Q p q t-4*k t*(t*x+y)*(x*U+y*z)

theorem Split.scale_eq {n x y p q V R T W L U z : α}
    (s : Split n x y p q V R T W L) (t : α)
    (h : 4*V-W=3*det x y p q*(x*U+y*z)) :
    scale x y p q (first V R T W t) (second V R T W t)=
      9*det x y p q^2*delta n x y p q U z t := by
  have hh : x*second V R T W t-y*first V R T W t =
      4*k t*(t*x+y)*(4*V-W)-3*n*det x y p q*Q p q t := by
    rw [s.v,s.r,s.s,s.w]
    unfold first second k det Q
    ring
  unfold scale
  rw [hh,h]
  unfold delta
  ring

end

open SumOfThreeCubes

theorem criterion {n U z : ℤ} {x y p q t : ℚ}
    (ha : 4*(x^3+n*p^3)-(y^3+n*q^3)=3*det x y p q*(x*U+y*z))
    (hb :
      first (x^3+n*p^3) (x^2*y+n*p^2*q) (x*y^2+n*p*q^2) (y^3+n*q^3) t*U+
      second (x^3+n*p^3) (x^2*y+n*p^2*q) (x*y^2+n*p*q^2) (y^3+n*q^3) t*z =
        -n*det x y p q*offset p q t)
    (hj : det x y p q ≠ 0) (hd : delta (n:ℚ) x y p q U z t ≠ 0)
    (hsq : IsSquare (3*delta (n:ℚ) x y p q U z t*U))
    (hdiv : U ∣ n-z^3) : IsSumOfThreeCubes n := by
  have h : Split (n:ℚ) x y p q (x^3+n*p^3) (x^2*y+n*p^2*q)
      (x*y^2+n*p*q^2) (y^3+n*q^3) (n*det x y p q^3) :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine h.solution ha hb ?_ ?_ hdiv
  · rw [h.scale_eq t ha]
    positivity
  · rw [h.scale_eq t ha]
    obtain ⟨r,hr⟩ := hsq
    refine ⟨3*det x y p q*r,?_⟩
    linear_combination 9*det x y p q^2*hr

#print axioms criterion

end ThreeCubesResearch.BinaryFamily
