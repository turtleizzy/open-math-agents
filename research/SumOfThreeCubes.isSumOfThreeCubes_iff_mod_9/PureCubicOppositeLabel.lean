import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace ThreeCubesResearch.PureCubicOppositeLabel

/-- A denominator-free reflection on all levels of the binary cubic. -/
theorem reflection_line {R : Type*} [CommRing R] (θ v c t : R) (hθ : θ^3=2) :
    (-2*c-θ*t)^3+(v+t)^3+(θ^2*c+t)^3 - (v^3-4*c^3) =
      3*(v-θ^2*c)*t*(t+(v+θ^2*c)) := by
  linear_combination (c^3*(θ^3+2)+6*θ*c^2*t-t^3)*hθ

theorem reflection_endpoint {R : Type*} [CommRing R] (θ v c : R) (hθ : θ^3=2) :
    -2*c+θ*(v+θ^2*c)=θ*v ∧ v-(v+θ^2*c)= -θ^2*c ∧
      θ^2*c-(v+θ^2*c)= -v := by
  exact ⟨by linear_combination c*hθ, by ring, by ring⟩

/-- Both signs occur as common coordinate residues. The level divided by three is
`-c` in characteristic three when `v = c + 3 j`. -/
theorem divided_level {R : Type*} [CommRing R] (c j : R) :
    (c+3*j)^3-4*c^3=3*(-c^3+3*c^2*j+9*c*j^2+9*j^3) := by ring

theorem two_labels : ∀ (θ v c : ZMod 3), θ^3=2 → v=c → c≠0 →
    (-2*c=c ∧ v=c ∧ θ^2*c=c) ∧ (θ*v= -c ∧ -θ^2*c= -c ∧ -v= -c) ∧
    -c^3= -c := by decide

/-- The scalar multiple also proves a field-uniform ordinary square test at the exact level. -/
theorem square_test {R : Type*} [CommRing R] (v c j : R) :
    (c+j)^3+(c-j)^3+(2*(v-5*c))^3-8*(v^3-4*c^3) =
      6*c*(j^2-(20*v^2-100*v*c+161*c^2)) := by ring

theorem square_parity (v c j : ℤ) (hj : j^2=20*v^2-100*v*c+161*c^2) :
    2 ∣ c+j := by
  have hm := congrArg (fun x : ℤ => (x : ZMod 2)) hj
  push_cast at hm
  have hd : ∀ (a b d : ZMod 2), a^2=20*d^2-100*d*b+161*b^2 → b+a=0 := by decide
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact hd _ _ _ hm)

theorem integral_return (v c j : ℤ) (hj : j^2=20*v^2-100*v*c+161*c^2) :
    ∃ x y : ℤ, x+y=c ∧ x-y=j ∧ x^3+y^3+(v-5*c)^3=v^3-4*c^3 := by
  obtain ⟨x,hx⟩ := square_parity v c j hj
  refine ⟨x,c-x,by ring,by omega,?_⟩
  have h := square_test v c j
  rw [hj, sub_self, mul_zero] at h
  have hj' : j=2*x-c := by omega
  rw [hj'] at h
  nlinarith only [h]

/-- The quadratic parametrization of the residual plane conic. -/
theorem quadratic_inputs {R : Type*} [CommRing R] (s t : R) :
    let v:=s^2+9*s*t-20*t^2
    let c:=s^2-5*t^2
    let j:=9*s^2-30*s*t+45*t^2
    j^2=20*v^2-100*v*c+161*c^2 ∧
      (5*s^2-15*s*t+20*t^2)^3+(-4*s^2+15*s*t-25*t^2)^3+
        (-4*s^2+9*s*t+5*t^2)^3=v^3-4*c^3 ∧ v-c=3*(3*s*t-5*t^2) := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

def trX {R : Type*} [CommRing R] (a b : R) : R :=
  a^3+6*a^2*b+3*a*b^2-b^3

def trY {R : Type*} [CommRing R] (a b : R) : R :=
  -a^3+3*a^2*b+6*a*b^2+b^3

def trD {R : Type*} [CommRing R] (a b e : R) : R :=
  3*e*(a^2+a*b+b^2)

theorem tripling_cubes {R : Type*} [CommRing R] (a b e : R) (he : e^3=a*b) :
    (trX a b)^3+(trY a b)^3=(a+b)*(trD a b e)^3 := by
  unfold trX trY trD
  linear_combination -27*(a+b)*(a^2+a*b+b^2)^3*he

theorem fixed_coordinate {R : Type*} [CommRing R] (v c : R) :
    let a:=2*v^3
    let b:= -4*c^3
    let e:= -2*v*c
    let d:=trD a b e
    (trX a b)^3+(trY a b)^3+(-v*d)^3=(v^3-4*c^3)*d^3 := by
  dsimp only
  have h := tripling_cubes (2*v^3) (-4*c^3) (-2*v*c) (by ring)
  linear_combination h

theorem cancel_nine {R : Type*} [CommRing R] (a f e : R) :
    trX a (a+3*f)=9*(a^3+3*a^2*f-3*f^3) ∧
      trY a (a+3*f)=9*(a^3+6*a^2*f+9*a*f^2+3*f^3) ∧
      trD a (a+3*f) e=9*e*(a^2+3*a*f+3*f^2) := by
  unfold trX trY trD
  exact ⟨by ring, by ring, by ring⟩

theorem integral_at_three : ∀ (a f e : ZMod 3), a≠0 → e≠0 →
    e*(a^2+3*a*f+3*f^2)≠0 ∧
    a^3+3*a^2*f-3*f^3≠0 ∧ a^3+6*a^2*f+9*a*f^2+3*f^3≠0 := by decide

end ThreeCubesResearch.PureCubicOppositeLabel

#print axioms ThreeCubesResearch.PureCubicOppositeLabel.reflection_line
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.reflection_endpoint
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.divided_level
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.two_labels
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.square_test
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.square_parity
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.integral_return
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.quadratic_inputs

#print axioms ThreeCubesResearch.PureCubicOppositeLabel.tripling_cubes
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.fixed_coordinate
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.cancel_nine
#print axioms ThreeCubesResearch.PureCubicOppositeLabel.integral_at_three
