import Dec30FormRoots

/-! The norm in the cubic algebra splits over the reals with the prescribed determinant. -/
namespace ThreeCubesResearch.Form

set_option maxHeartbeats 1600000

def prodForm {R : Type*} [CommRing R] (e b c h x y z : R) :=
  x^3+(-b*y+c*z)*x^2+(e*c*y^2+(-b*c-3*e*h)*y*z-b*h*z^2)*x+
    e^2*h*y^3+e*(c^2+2*b*h)*y^2*z+h*(b^2-2*e*c)*y*z^2+e*h^2*z^3

def Split (e b c h : ℝ) : Prop :=
  ∃ u v w i j k : ℝ,
    ((v-u)*(k-i)-(w-u)*(j-i))^2=discr e b c h ∧
    ∀ x y z : ℝ, (x+u*y+i*z)*(x+v*y+j*z)*(x+w*y+k*z)=prodForm e b c h x y z

theorem finite_split (e r s t : ℝ) :
    Split e (-e*(r+s+t)) (e*(r*s+r*t+s*t)) (e*r*s*t) := by
  refine ⟨e*r,e*s,e*t,e*s*t,e*r*t,e*r*s,?_,?_⟩
  · unfold discr;ring
  · intro x y z
    unfold prodForm
    ring

theorem infinite_split (b c h : ℝ) (p : 0< discr (0:ℝ) b c h) :
    Split 0 b c h := by
  have e : discr (0:ℝ) b c h=b^2*(c^2+4*b*h) := by unfold discr;ring
  rw [e] at p
  have q := pos_of_mul_pos_right p (sq_nonneg _)
  let z := Real.sqrt (c^2+4*b*h)
  have g : z^2=c^2+4*b*h := Real.sq_sqrt q.le
  refine ⟨-b,0,0,0,(c+z)/2,(c-z)/2,?_,?_⟩
  · rw [e]
    linear_combination b^2*g
  · intro x y w
    unfold prodForm
    linear_combination -(x-b*y)*w^2/4*g

theorem split {e b c h : ℝ} (p : 0< discr e b c h) : Split e b c h := by
  by_cases d : e=0
  · subst e;exact infinite_split b c h p
  obtain ⟨r,s,t,rfl,rfl,rfl⟩ := roots d p
  exact finite_split e r s t

#print axioms split

end ThreeCubesResearch.Form
