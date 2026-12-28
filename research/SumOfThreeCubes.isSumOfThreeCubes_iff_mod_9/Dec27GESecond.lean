import Dec27GEMordell

/-! A second pencil and a quartic relation on the simple-pole split parametrization. -/
namespace ThreeCubesResearch.Dec27GE.Second
open ThreeCubesResearch.Dec27GE.Mordell ThreeCubesResearch.Dec27GE.Quadratic

variable {K : Type*} [Field K] [CharZero K]

def W (a u : K) := 9-21*u+23*u^2+a*u^3
def G (a u : K) :=
  (a^2-1)*u^3+(46*a+18)*u^2+(394-42*a)*u+18*a-466

omit [CharZero K] in
theorem pencil {u a m v : K} (hu : u≠0) :
    (W a u)^2=H (u-3)+32*m*(u*v)^3 ↔ G a u=32*m*v^3 := by
  unfold W H G
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 3 hu)
    linear_combination h
  · intro h
    linear_combination u^3*h

theorem flex {u m v : K} :
    G 1 u=32*m*v^3 ↔ (4*u+11)^2=8*m*v^3+233 := by
  unfold G
  constructor
  · intro h
    linear_combination h/4
  · intro h
    linear_combination 4*h

omit [CharZero K] in
theorem quartic (p h r : K) (_hp : p≠0) (hh : h≠0) :
    let A := p^2/h
    let B := h^2*f r/p
    let C := -h*(8*r+1)
    (3*p)^4+6*A*C*(3*p)^2+8*A^2*B*(3*p)-3*A^2*C^2=0 := by
  dsimp
  unfold f
  field_simp
  ring

end ThreeCubesResearch.Dec27GE.Second

#print axioms ThreeCubesResearch.Dec27GE.Second.pencil
#print axioms ThreeCubesResearch.Dec27GE.Second.flex
#print axioms ThreeCubesResearch.Dec27GE.Second.quartic
