import Dec29ICNSextic
import Dec29ICNRankThree

/-! Passing through the fixed numerical factors, the third mark, and integral images. -/

namespace ThreeCubesResearch.ICN.Sextic

variable {R : Type*} [CommRing R] [IsDomain R]

theorem normalize {n h l a b m u v y z : R}
    (hh : h ≠ 0) (hl : l ≠ 0)
    (ha : A (n*h^3) a b = h*l*u) (hb : B (n*h^3) a b = h*l*v)
    (hy : Y (n*h^3) a b = l*y) (hz : Z (n*h^3) a b = l*z)
    (hm : F (n*h^3) a b = h^3*l^3*m) :
    u^3 + m = n*z^3 ∧ v^3 + m = n*y^3 ∧
    v-u = n*h^2*(y-z) := by
  obtain ⟨e,f⟩ := marks (n*h^3) a b
  have g := (secant (n*h^3) a b).2
  rw [ha,hz,hm] at e
  rw [hb,hy,hm] at f
  rw [ha,hb,hy,hz] at g
  have hn := mul_ne_zero hh hl
  refine ⟨mul_left_cancel₀ (pow_ne_zero 3 hn) ?_,
    mul_left_cancel₀ (pow_ne_zero 3 hn) ?_,mul_left_cancel₀ hn ?_⟩
  · linear_combination e
  · linear_combination f
  · linear_combination g

omit [IsDomain R] in
theorem integral_point {n m u z : R} (h : u^3 + m = n*z^3) :
    let X := n*u*z
    let Y := n*u^3
    Y*(Y+n*m) = X^3 := by
  simpa using Line.RankThree.weierstrass
    (b:=1) (a:=u) (n:=n) (d:=z) (m:=m) (by simpa)

omit [IsDomain R] in
theorem cube_level {c m u z : R} (h : u^3 + m = c^3*z^3) :
    (c*z)^3 + (-u)^3 = m := by
  linear_combination -h

theorem third {n m w x y z I : R} (hxy : x ≠ y)
    (hx : (w*x+I)^3 + m = n*x^3) (hy : (w*y+I)^3 + m = n*y^3)
    (hz : (w^3-n)*(x+y+z) = -3*w^2*I) :
    (w*z+I)^3 + m = n*z^3 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  linear_combination (z-y)*hx+(x-z)*hy+(x-y)*(z-x)*(z-y)*hz

omit [IsDomain R] in
theorem slope (n h : R) :
    (n*h^2)^3 - n = n*((n*h^3)^2-1) := by ring

omit [IsDomain R] in
theorem scaled_height {n m w z u E : R}
    (hz : u^3 + m = n*z^3) (he : E = w^3 - n) :
    (E*u)^3 + m*(w^3-n)^3 = n*(E*z)^3 := by
  rw [← he]
  linear_combination E^3*hz

#print axioms normalize
#print axioms integral_point
#print axioms cube_level
#print axioms third
#print axioms slope
#print axioms scaled_height
end ThreeCubesResearch.ICN.Sextic
