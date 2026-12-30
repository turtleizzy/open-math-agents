import Dec30CBContent

/-! The level forces a linear divisor bound for primitive directions. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

theorem hdiv (e : IsCoprime u v) (p : x^3+y^3+z^3=n)
    (r : g*((u+v)*x-v*y)=a*u*H u v) (s : g*z=d*H u v) : H u v ∣ n*g := by
  have hv : IsCoprime (H u v) v := by
    rw [show H u v=u^2+(u+v)*v by unfold H;ring]
    exact e.pow_left.add_mul_right_left _
  apply (hv.pow_right (n:=3)).dvd_of_dvd_mul_right
  let q := (v*y)^2+(v*y)*((u+v)*x)+((u+v)*x)^2
  have t : v^3+(u+v)^3=H u v*(u+2*v) := by unfold H;ring
  refine ⟨d*v^3*z^2+g*(u+2*v)*x^3-a*u*q,?_⟩
  unfold q
  linear_combination -g*v^3*p+v^3*z^2*s+g*x^3*t-
    ((v*y)^2+(v*y)*((u+v)*x)+((u+v)*x)^2)*r

theorem Hit.scale (p : Row n a b c d) (w : Hit n a b d u v g) : H u v ∣ n*g := by
  obtain ⟨x,y,z,e,hx,hy,hz⟩ := w.solve p
  refine hdiv w.dir e (a:=a) ?_ hz.symm
  have h := (basic (a:=a) (b:=b) (u:=u) (v:=v)).2.1
  rw [hx,hy] at h
  linear_combination h

theorem Hit.sharp (p : Row n a b c d) (w : Hit n a b d u v g) : H u v ∣ n*(a-b) := by
  apply (hcop w.dir).dvd_of_dvd_mul_right
  rw [mul_assoc]
  exact (w.scale p).trans (mul_dvd_mul_left _ w.cross.1)

theorem Hit.coordinate (p : Row n a b c d) (w : Hit n a b d u v g)
    (e : d*H u v=g*z) : z ∣ n*d := by
  obtain ⟨s,hs⟩ := w.scale p
  refine ⟨s,?_⟩
  apply mul_right_cancel₀ (hpos w.dir).ne'
  linear_combination n*e+z*hs

theorem Hit.bounds (p : Row n a b c d) (w : Hit n a b d u v g) (hn : n≠0) (e : a≠b) :
    3*u^2 ≤ 4*|n*(a-b)| ∧ 3*v^2 ≤ 4*|n*(a-b)| := by
  have bd : H u v ≤ |n*(a-b)| := by
    have f := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hn (sub_ne_zero.mpr e)))
      (show H u v ∣ |n*(a-b)| by rw [dvd_abs];exact w.sharp p)
    exact f
  unfold H at bd
  constructor
  · nlinarith [sq_nonneg (u+2*v)]
  nlinarith [sq_nonneg (2*u+v)]

#print axioms hdiv
#print axioms Hit.sharp
#print axioms Hit.coordinate
#print axioms Hit.bounds

end ThreeCubesResearch.Bridge
