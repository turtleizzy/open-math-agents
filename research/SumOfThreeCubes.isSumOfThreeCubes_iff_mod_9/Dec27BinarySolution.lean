import Dec27BinarySplit
import Dec27NormSquareTest

/-! A sufficient criterion for signed integral points. The two frame equations
are linear in the candidate pair sum and last coordinate. -/

namespace ThreeCubesResearch.BinaryFamily

open SumOfThreeCubes

theorem Split.solution {n U z : ℤ} {x y p q V R T W L t : ℚ}
    (h : Split (n:ℚ) x y p q V R T W L)
    (ha : 4*V-W=3*det x y p q*(x*U+y*z))
    (hb : first V R T W t*U+second V R T W t*z= -n*det x y p q*offset p q t)
    (hd : scale x y p q (first V R T W t) (second V R T W t) ≠ 0)
    (hsq : IsSquare (3*scale x y p q (first V R T W t) (second V R T W t)*U))
    (hdiv : U ∣ n-z^3) : IsSumOfThreeCubes n := by
  obtain ⟨h1,h2⟩ := h.values t U z ha hb
  obtain ⟨r,hr⟩ := hsq
  let D := scale x y p q (first V R T W t) (second V R T W t)
  have h3 := h.identity t
  change _=4*(n:ℚ)*D^3 at h3
  rw [h1,h2] at h3
  refine NormSquare.extract (D:=3*D) (H:=3*root V R T W L t) (r:=r)
    (mul_ne_zero (by norm_num) hd) rfl rfl (by rw [hr,sq]) hdiv ?_
  unfold D at *
  linear_combination 27*h3

#print axioms Split.solution

end ThreeCubesResearch.BinaryFamily
