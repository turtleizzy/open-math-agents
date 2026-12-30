import Dec29FXFixedOne

/-! Fixed chart, reciprocal identity and the exceptional local model for Dec29FXFixedOne. -/
namespace ThreeCubesResearch.FX.FixedOne
section
variable {R : Type*} [CommRing R]

def ell (a b x y : R) := (2*b-a)*x+(2*a-b)*y

theorem linear_test {u v w k a b x y : R}
    (he : q a b = k)
    (hx : edgeX u v w k = k*(a*x-(a-b)*y))
    (hy : edgeY u v w k = k*((a-b)*x+b*y)) :
    ell a b (edgeX u v w k) (edgeY u v w k) = k^2*(x+y) := by
  rw [hx,hy]
  unfold q at he
  unfold ell
  linear_combination k*(x+y)*he

theorem poly_chart {a d b w : R}
    (hw : 3*w = 3*a^2*b-3*a*d*b^2+d^2*b^3+3*(-a+d*b)^2-d^2) (k : R) :
    base (-a+d*b+d) (-a+d*b) w k = a^3+3*k := by
  unfold base
  linear_combination d*hw

theorem face_chart (d t w D : R)
    (hw : 3*d*w = D+(d*t)^3+3*d*(d*t)^2-d^3) :
    d*((d*t+d)*(d*t)) = d^3*(t*(t+1)) ∧
    3*(d*w) = d^3*(t^3+3*t^2-1)+D := by
  constructor
  · ring
  · linear_combination hw

def recip (a b k t s x y : R) :=
  q x y * ell a b x y -
    k*s*ell a b ((3*t+2)*x-y) (x+(3*t+1)*y) +
    k^2*s*(ell a b 2 1 + 1)

set_option maxHeartbeats 2200000 in
theorem reciprocal (a b k d t w : R) :
    let u := d*t+d
    let v := d*t
    recip a b k t (d^3) (d*(u*v)) (d*w) =
      d^3*(k^2-ell a b (edgeX u v w k) (edgeY u v w k)) := by
  dsimp only
  unfold recip ell edgeX edgeY pole q
  ring

theorem reciprocal_norm (t : R) :
    q (3*t*(t+1)) (t^3+3*t^2-1) = (t^2+t+1)^3 := by
  unfold q
  ring

theorem separate (a b x y : R) :
    (2*b-a)*ell a b (-y) (x-y)-(2*a-b)*ell a b x y =
      -(3*q a b)*y := by
  unfold ell q
  ring

theorem pole_value {w : R} (hw : w^2+w+1 = 0) (D k : R) :
    ((w-w^2)^3*D-9*k*(3*w+2+w^2)) =
    -3*(D+3*k)*(w-w^2) := by
  linear_combination (D*(-w^4+4*w^3-6*w^2+3*w)-18*k)*hw

theorem pole_sign {w : R} (hw : w^2+w+1=0) :
    (w-w^2)^2 = -3 := by
  linear_combination (w^2-3*w+3)*hw

/-- Coordinates when T is bar(e)R. -/
theorem local_model (a b r s z u v : R) :
    let f := (a-b)*r+b*s
    let g := a*s-b*r
    let x := (z+u)*s+(u-v)*(r-s)-(a+b)
    let y := (z+u)*(s-r)+(u-v)*r-(2*b-a)
    q f g = q a b*q r s ∧
    a*x-(a-b)*y = (z+u)*f-(u-v)*g-2*q a b ∧
    (a-b)*x+b*y = (z+v)*g+(u-v)*f-q a b := by
  dsimp only
  unfold q
  refine ⟨by ring,by ring,by ring⟩

theorem seed_slope (a b z k t r s p : R) (hb : 3*b = -1) :
    let f := z^2*t+t^2*r
    let g := t^2*s
    let A := (2*k*z+t*p)*f-k*z*g-2*k^2
    let B := (k*z+t*p)*g+k*z*f-k^2
    ell a b A B - k^2 =
      -(k*z^3)*t +
       t^2*((2*b-a)*(2*k*z*r+p*(z^2+t*r)-k*z*s)+
        (2*a-b)*((k*z+t*p)*s+k*z*r)) := by
  dsimp only
  unfold ell
  linear_combination (k*z^3*t-k^2)*hb
end

#print axioms linear_test
#print axioms poly_chart
#print axioms face_chart
#print axioms reciprocal
#print axioms reciprocal_norm
#print axioms separate
#print axioms pole_value
#print axioms pole_sign
#print axioms local_model
#print axioms seed_slope
end ThreeCubesResearch.FX.FixedOne
