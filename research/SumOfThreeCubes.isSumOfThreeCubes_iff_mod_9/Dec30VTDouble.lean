import Dec30VTFinal

/-! An exact factorization of two-step transfers from any point of a mixed Pell seed. -/
namespace ThreeCubesResearch.VT.Index

open NX.Toric PellGrid Pell.Solution₁
set_option maxHeartbeats 2400000

namespace Double

variable {a b c A B C n u v x y : ℤ}

def R (b c v x y : ℤ) := c*x-v^2*(c+2*b)*y
def S (a c v x y : ℤ) := c*x+v^2*(c+2*a)*y

theorem first (l : ell u v≠0) (h : x^2-discr u v*y^2=1)
    (w : X n u v C=(x^2+discr u v*y^2)*X n u v c+
      discr u v*(2*x*y)*Y v a b) :
    C=(x^2+discr u v*y^2)*c+2*x*y*v^2*(a-b)-2*v^4*y^2*n := by
  apply mul_left_cancel₀ l
  unfold X Y discr ell at *
  linear_combination w-v^3*n*h

theorem transfer (v0 : v≠0) (n0 : a+b+c=n) (n1 : A+B+C=n) (z : v^3*a*b=u^3*c^2)
    (h : x^2-discr u v*y^2=1)
    (w : C=(x^2+discr u v*y^2)*c+2*x*y*v^2*(a-b)-2*v^4*y^2*n)
    (t : Y v A B=2*x*y*X n u v c+(x^2+discr u v*y^2)*Y v a b) :
    c^2*A=a*(R b c v x y)^2 ∧ c^2*B=b*(S a c v x y)^2 ∧ c*C=R b c v x y*S a c v x y := by
  subst n
  unfold X Y discr ell at *
  have u0 : 2*v≠0 := mul_ne_zero (by decide) v0
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ u0
    unfold R
    linear_combination c^2*v*n1+c^2*t-c^2*v*w-c^2*v*(a+b+c)*h+
      8*y*(-b*v^2*y-c*v^2*y+c*x)*z
  · apply mul_left_cancel₀ u0
    unfold S
    linear_combination c^2*v*n1-c^2*t-c^2*v*w-c^2*v*(a+b+c)*h-
      8*y*(a*v^2*y+c*v^2*y+c*x)*z
  unfold R S
  linear_combination c*w+4*v*y^2*z

end Double

variable {n : ℤ} {P : Test} (s : Seed n P)
open Double

theorem doubling (i j : ℕ) :
    let o := point s i
    let h := point s (i+2*j)
    let e := step s^j
    let r := R o.b o.c s.v e.x e.y
    let t := S o.a o.c s.v e.x e.y
    o.c^2*h.a=o.a*r^2 ∧ o.c^2*h.b=o.b*t^2 ∧ o.c*h.c=r*t ∧
      t-r=2*s.v^2*n*e.y := by
  let o := point s i
  let g := point s (i+2*j)
  let e := step s^j
  have w := (g.x.trans (move s i (2*j)).1)
  have t := (g.y.trans (move s i (2*j)).2)
  rw [show step s^(2*j)=step s^j*step s^j by rw [←pow_add];congr 1;omega] at w t
  rw [x_mul,y_mul,←o.x,←o.y] at w t
  have u : (step s^j).x*(step s^j).x+discr s.u s.v*((step s^j).y*(step s^j).y)=
      e.x^2+discr s.u s.v*e.y^2 := by unfold e;ring
  have v : (step s^j).x*(step s^j).y+(step s^j).y*(step s^j).x=2*e.x*e.y := by
    unfold e;ring
  rw [u,v] at w t
  have k := first s.signs.1.ne' e.prop w
  obtain ⟨a,b,c⟩ := transfer s.pos.ne' o.mixed.row.level g.mixed.row.level (sphere s i) e.prop k t
  refine ⟨a,b,c,?_⟩
  change S o.a o.c s.v e.x e.y-R o.b o.c s.v e.x e.y=2*s.v^2*n*e.y
  unfold R S
  linear_combination 2*s.v^2*e.y*o.mixed.row.level

#print axioms doubling

end ThreeCubesResearch.VT.Index
