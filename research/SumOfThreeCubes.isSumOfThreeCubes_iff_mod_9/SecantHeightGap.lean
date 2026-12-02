import SecantRepulsion

/-! A rational point outside the tangent plane of a fixed rational center
has a quantitative real separation from it. The coefficient of the
linear term is an integer and the surface equation expresses that term
using only quadratic and cubic coordinate differences. -/
namespace ThreeCubesResearch.SecantHeightGap

open CubeDescentFamily SecantRepulsion

theorem polar_identity {n d e : ℤ} {P Q : Vector}
    (hp : total P=n*d^3) (hq : total Q=n*e^3) :
    3*d*e^2*mixed n P Q d e =
      total (difference P Q d e)-3*e*polar (difference P Q d e) P := by
  unfold mixed total polar difference at *
  linear_combination (2*e^3)*hp+d^3*hq

private theorem bounds {D P : Vector} {H J : ℤ}
    (hP : ∀ i, |P i|≤H) (hD : ∀ i, |D i|≤J) :
    |total D| ≤ 3*J^3 ∧ |polar D P| ≤ 3*J^2*H := by
  have hJ : 0≤J := (abs_nonneg _).trans (hD 0)
  have cube (i : Fin 3) : |D i^3|≤J^3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hD _) _
  have prod (i : Fin 3) : |D i^2*P i|≤J^2*H := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hD _) _) (hP _) (abs_nonneg _) (sq_nonneg _)
  have sum3 (x y z : ℤ) : |x+y+z|≤|x|+|y|+|z| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  constructor
  · exact (sum3 _ _ _).trans (by linarith [cube 0,cube 1,cube 2])
  · exact (sum3 _ _ _).trans (by linarith [prod 0,prod 1,prod 2])

theorem separation {n d e H J : ℤ} {P Q : Vector}
    (hd : 0<d) (he : 0<e) (hp : total P=n*d^3) (hq : total Q=n*e^3)
    (hP : ∀ i, |P i|≤H) (hD : ∀ i, |difference P Q d e i|≤J) :
    d*e^2*|mixed n P Q d e| ≤ J^2*(J+3*e*H) := by
  obtain ⟨u,v⟩ := bounds hP hD
  have hx := congrArg abs (polar_identity hp hq)
  have hpos : 0≤3*d*e^2 := by positivity
  have hpos' : 0≤3*e := by positivity
  rw [abs_mul,abs_of_nonneg hpos] at hx
  have ht := abs_sub (total (difference P Q d e)) (3*e*polar (difference P Q d e) P)
  rw [← hx,abs_mul,abs_of_nonneg hpos'] at ht
  nlinarith [mul_le_mul_of_nonneg_left v hpos']

/-- When the points are close in the real topology, the integer height
of their coordinate differences grows at least as the square root of
the second denominator. -/
theorem near {n d e H J : ℤ} {P Q : Vector}
    (hd : 0<d) (he : 0<e) (hp : total P=n*d^3) (hq : total Q=n*e^3)
    (hP : ∀ i, |P i|≤H) (hD : ∀ i, |difference P Q d e i|≤J)
    (hsmall : J≤e) (hne : mixed n P Q d e≠0) : d*e≤(1+3*H)*J^2 := by
  have hl : 1≤|mixed n P Q d e| := by have := abs_pos.2 hne; omega
  have hg := separation hd he hp hq hP hD
  have hu := mul_le_mul_of_nonneg_left hsmall (sq_nonneg J)
  have hlo := mul_le_mul_of_nonneg_left hl (show 0≤d*e^2 by positivity)
  apply le_of_mul_le_mul_right (a:=e) _ he
  nlinarith

end ThreeCubesResearch.SecantHeightGap
