import Dec30CBScale

/-! Arithmetic of a fixed nonzero slope. The scale divides a fixed multiple of the product of the first two outputs. -/

namespace ThreeCubesResearch.Bridge

open NX.Toric

set_option maxHeartbeats 2100000

variable {n a b c d u v g x y z : ℤ}

variable {s k p q m : ℤ}

structure Slice (m p q a b c d : ℤ) : Prop where
  row : Row m a b c d
  dn : d≠0
  ratio : q*d=p*c

theorem scaled (r : Row n a b c d) (hn : n≠0) (hd : d≠0) (e : q*d=p*c) :
    Slice (n^2) p q (n*a) (n*b) (n*c) (n*d) := by
  exact ⟨⟨by linear_combination n*r.level,by linear_combination n^3*r.cube⟩,
    mul_ne_zero hn hd,by linear_combination n*e⟩

theorem Slice.conic (r : Slice m p q a b c d) :
    p*(a+b)+q*d=p*m ∧ q*(a*b)=p*d^2 := by
  refine ⟨by linear_combination p*r.row.level+r.ratio,?_⟩
  apply mul_right_cancel₀ r.dn
  linear_combination a*b*r.ratio+p*r.row.cube

theorem Chart.multiple (t : Chart a b d s k u v x y z) (r : Slice m p q a b c d) :
    s ∣ q*(a*y+b*x) := by
  refine ⟨q*(x^2-x*y+y^2)+p*z^2,?_⟩
  apply mul_left_cancel₀ t.nz
  linear_combination q*t.relations.2.2 + r.conic.2-p*(d+s*z)*t.last

theorem Chart.product (t : Chart a b d s k u v x y z) (r : Slice m p q a b c d) :
    s ∣ p^2*q*m^2*x*y := by
  obtain ⟨l,hl⟩ := t.multiple r
  have e : q*(a*b)=p*(s*z)^2 := by rw [t.last];exact r.conic.2
  have f : p*m=p*(a+b)+q*(s*z) := by rw [t.last];exact r.conic.1.symm
  refine ⟨p^2*((a*x+b*y)*l-p*s*z^2*(x-y)^2)+
    q^2*z*(2*p*(a+b)+q*(s*z))*x*y,?_⟩
  linear_combination q*x*y*(p*m+p*(a+b)+q*s*z)*f+
    p^2*(a*x+b*y)*hl-p^2*(x-y)^2*e

theorem Chart.sum (t : Chart a b d s k u v x y z) (e : x^3+y^3+z^3=n) (r : Row m a b c d) :
    n*s^3=m*a*b+k*s*(u*x-v*y)*L a b u v := by
  have f := level r u v
  have i : A a b u v=s*x*H u v := by unfold A;rw [t.diff,t.left];ring
  have j : B a b u v=s*y*H u v := by unfold B;rw [t.diff,t.right];ring
  unfold form at f
  rw [i,j,t.diff,t.j,← t.last] at f
  apply mul_left_cancel₀ (pow_ne_zero 3 (hpos t.dir).ne')
  linear_combination f-s^3*H u v^3*e

theorem Chart.factor (t : Chart a b d s k u v x y z) (e : x^3+y^3+z^3=n)
    (r : Slice m p q a b c d) :
    (q*n*s-m*p*z^2)*(u+v)=(q*x*y-p*z^2)*L a b u v := by
  have i : q*(a*b)=p*(s*z)^2 := by rw [t.last];exact r.conic.2
  apply mul_left_cancel₀ (pow_ne_zero 2 t.nz)
  linear_combination q*(u+v)*(t.sum e r.row)-q*L a b u v*t.linear+
    (m*(u+v)-L a b u v)*i

#print axioms scaled
#print axioms Slice.conic
#print axioms Chart.product
#print axioms Chart.factor

end ThreeCubesResearch.Bridge
