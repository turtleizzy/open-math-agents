import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Plane sections from two reciprocal twists. -/
namespace ThreeCubesResearch.ReciprocalPlane

section
variable {K : Type*} [CommRing K] {a b c e d : K}

def norm (d r s t : K) : K := r^3+d*s^3+d^2*t^3-3*d*r*s*t
def A (a b c e : K) := a^2*c+b^2*e
def B (a b c e : K) := a*c^2+b*e^2
def H (a c d : K) := d*a^3-c^3
def plane (a b c e d X Y Z : K) : K := a*c*X+b*e*Y+d*Z

theorem transfer (ha : a^3+b^3=d) (hb : c^3+e^3=d^2) (r s t : K) :
    (a*s+c*t)^3+(b*s+e*t)^3+r^3 =
    norm d r s t+3*s*t*plane a b c e d (a*s+c*t) (b*s+e*t) r := by
  unfold norm plane
  linear_combination s^3*ha+t^3*hb

theorem line (a b c e d r s t : K) :
    plane a b c e d (a*s+c*t) (b*s+e*t) r=d*r+A a b c e*s+B a b c e*t := by
  unfold plane A B
  ring

def x (a b c e u v : K) : K := a^2*e*u+b*c^2*v
def y (a b c e u v : K) : K := b^2*c*u+a*e^2*v
def z (a b c e d u v : K) : K := -c*e*u-a*b*d*v

theorem diagonal (ha : a^3+b^3=d) (hb : c^3+e^3=d^2) (u v : K) :
    x a b c e u v ^ 3 + y a b c e u v ^ 3 + z a b c e d u v ^ 3 =
    H a c d ^ 2 * (u^3+d*v^3) := by
  unfold x y z H
  linear_combination
    (c^3*(b^3-a^3+d)*u^3+3*a*b*c^2*e^2*u^2*v+(c^6-a^3*d^3)*v^3)*ha+
    ((a^6-c^3)*u^3+3*a^2*b^2*c*e*u*v^2+a^3*(e^3-c^3+d^2)*v^3)*hb

theorem member (ha : a^3+b^3=d) (hb : c^3+e^3=d^2) (u v : K) :
    plane a b c e d (x a b c e u v) (y a b c e u v) (z a b c e d u v)=0 := by
  unfold plane x y z
  linear_combination c*e*u*ha+a*b*v*hb

theorem minor (ha : a^3+b^3=d) (hb : c^3+e^3=d^2) :
    (a*e)^3-(b*c)^3=d*H a c d := by
  unfold H
  linear_combination a^3*hb-c^3*ha

end

theorem norm_inverse {a b c e d X Y Z : ℚ}
    (ha : a^3+b^3=d) (hb : c^3+e^3=d^2)
    (h : plane a b c e d X Y Z=0) (hne : a*e-b*c≠0) :
    ∃ s t : ℚ, a*s+c*t=X ∧ b*s+e*t=Y ∧ d*Z+A a b c e*s+B a b c e*t=0 ∧
      norm d Z s t = X^3+Y^3+Z^3 := by
  let s := (e*X-c*Y)/(a*e-b*c)
  let t := (a*Y-b*X)/(a*e-b*c)
  have es : s*(a*e-b*c)=e*X-c*Y := div_mul_cancel₀ _ hne
  have et : t*(a*e-b*c)=a*Y-b*X := div_mul_cancel₀ _ hne
  have hx : a*s+c*t=X := by
    apply mul_right_cancel₀ hne
    linear_combination a*es+c*et
  have hy : b*s+e*t=Y := by
    apply mul_right_cancel₀ hne
    linear_combination b*es+e*et
  refine ⟨s,t,hx,hy,?_,?_⟩
  · rw [←line,hx,hy,h]
  · have q := transfer ha hb Z s t
    rw [hx,hy,h,mul_zero,add_zero] at q
    exact q.symm

open SumOfThreeCubes

theorem norm_sufficient {n a b c e d r s t : ℤ} (ha : a^3+b^3=d) (hb : c^3+e^3=d^2)
    (h : d*r+A a b c e*s+B a b c e*t=0)
    (hn : norm d r s t=n) : IsSumOfThreeCubes n := by
  refine ⟨a*s+c*t,b*s+e*t,r,?_⟩
  rw [transfer ha hb,line,h,hn,mul_zero,add_zero]

#print axioms norm_inverse
#print axioms norm_sufficient
#print axioms diagonal
end ThreeCubesResearch.ReciprocalPlane
