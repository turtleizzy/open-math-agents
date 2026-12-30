import Dec29FXFixedOneWild

/-! Variable coefficient versions of the identities used in Dec29FXFixedCoefficient. -/
namespace ThreeCubesResearch.FX.FixedOne
section
variable {R : Type*} [CommRing R]

theorem coefficient_curve (h x z : R) :
    4*(z^3+h*q x (h-x))-h^3 = 4*z^3+3*h*(2*x-h)^2 := by
  unfold q
  ring

theorem singular_perturb {x h t : R} (hx : 2*x=h+6*h*t^3) :
    4*((-3*h*t^2)^3+h*q x (h-x))=h^3 := by
  have e := coefficient_curve h x (-3*h*t^2)
  rw [hx] at e
  linear_combination e

theorem coefficient_test {u v w k h a b x y : R}
    (he : q a b = h*k)
    (hx : edgeX u v w k = k*(a*x-(a-b)*y))
    (hy : edgeY u v w k = k*((a-b)*x+b*y)) :
    ell a b (edgeX u v w k) (edgeY u v w k) = h*k^2*(x+y) := by
  rw [hx,hy]
  unfold q at he
  unfold ell
  linear_combination k*(x+y)*he

theorem coefficient_reciprocal {a b k d t w h x y : R}
    (he : q a b = h*k)
    (hx : edgeX (d*t+d) (d*t) w k = k*(a*x-(a-b)*y))
    (hy : edgeY (d*t+d) (d*t) w k = k*((a-b)*x+b*y)) :
    recip a b k t (d^3) (d*((d*t+d)*(d*t))) (d*w) + k^2*d^3*(h^2-1)
      = d^3*h*k^2*(h-(x+y)) := by
  have m := reciprocal a b k d t w
  dsimp only at m
  rw [coefficient_test he hx hy] at m
  rw [m]
  ring

theorem coefficient_local {a b h k r s z u v x y : R}
    (he : q a b = h*k)
    (hx : h*x = h*((z+u)*s+(u-v)*(r-s))-(a+b))
    (hy : h*y = h*((z+u)*(s-r)+(u-v)*r)-(2*b-a)) :
    let f := (a-b)*r+b*s
    let g := a*s-b*r
    q f g = h*k*q r s ∧
    h*(a*x-(a-b)*y) = h*((z+u)*f-(u-v)*g-2*k) ∧
    h*((a-b)*x+b*y) = h*((z+v)*g+(u-v)*f-k) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← he]
    unfold q
    ring
  · unfold q at he
    linear_combination a*hx-(a-b)*hy-2*he
  · unfold q at he
    linear_combination (a-b)*hx+b*hy-he

theorem coefficient_seed (a b z k t r s p h : R) (hb : 3*b = -h^2) :
    let f := z^2*t+t^2*r
    let g := t^2*s
    let A := (2*k*z+t*p)*f-k*z*g-2*k^2
    let B := (k*z+t*p)*g+k*z*f-k^2
    ell a b A B - h^2*k^2 =
      -(h^2*k*z^3)*t +
       t^2*((2*b-a)*(2*k*z*r+p*(z^2+t*r)-k*z*s)+
        (2*a-b)*((k*z+t*p)*s+k*z*r)) := by
  dsimp only
  unfold ell
  linear_combination (k*z^3*t-k^2)*hb
end

theorem coefficient_necessary {h x y n z p : ℤ} (hn : n=z^3+h*q x y)
    (hp : p ∣ h) : p ∣ n-z^3 := by
  rw [hn,add_sub_cancel_left]
  exact dvd_mul_of_dvd_left hp _

theorem coefficient_mod {h x y n z m : ℤ} (hn : n=z^3+h*q x y)
    (hf : m ∣ h-(x+y)) : m ∣ n-(z^3+x^3+y^3) := by
  rw [show n-(z^3+x^3+y^3)=(h-(x+y))*q x y by
    linear_combination hn + pair x y]
  exact dvd_mul_of_dvd_left hf _

#print axioms coefficient_curve
#print axioms singular_perturb
#print axioms coefficient_test
#print axioms coefficient_reciprocal
#print axioms coefficient_local
#print axioms coefficient_seed
#print axioms coefficient_necessary
#print axioms coefficient_mod
end ThreeCubesResearch.FX.FixedOne
