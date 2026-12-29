import Dec29FXClusterJets

/-! Tangent parametrization at the split primes. The identities hold
over a commutative ring after clearing denominators. The hypotheses
for r and r' are C r = -3 Q and its differentiated form. -/

namespace ThreeCubesResearch.FX.Moving.Curve
variable {R : Type*} [CommRing R]
abbrev Point (R : Type*) := Fin 3 → R

def F (x : Point R) : R := x 0^3+x 1^3+x 2^3
def L (x y : Point R) : R := x 0*y 0^2+x 1*y 1^2+x 2*y 2^2
def tr (x y z : Point R) : R := x 0*y 0*z 0+x 1*y 1*z 1+x 2*y 2*z 2
def mix (x : Point R) (t : R) (v : Point R) : Point R := fun i => x i+t*v i

theorem expand (x v : Point R) (t : R) :
    F (mix x t v)=F x+3*t*L v x+3*t^2*L x v+t^3*F v := by
  simp [mix,F,L]
  ring

theorem expandL (e x v : Point R) (t : R) :
    L e (mix x t v)=L e x+2*t*tr e x v+t^2*L e v := by
  simp [mix,L,tr]
  ring

theorem linearL (u e x : Point R) (s : R) :
    L (mix u s e) x=L u x+s*L e x := by
  simp [mix,L]
  ring

variable {P e u V : Point R} {r r' s s₀ t : R}

theorem level (tv : L V P=0) (hr : r*F V+3*L P V=0) :
    F (mix P r V)=F P ∧ L (mix P r V) P=F P := by
  constructor
  · rw [expand,tv]
    linear_combination r^2*hr
  · rw [linearL,tv,show L P P=F P by simp [L,F]; ring]
    ring

theorem alongV (tv : L V P=0) (hr : r*F V+3*L P V=0) :
    3*L V (mix P r V)=r^2*F V := by
  rw [expandL,tv,show tr V P V=L P V by simp [L,tr];ring,
    show L V V=F V by simp [L,F];ring]
  linear_combination 2*r*hr

theorem alongE (te : L e P=0)
    (dr : r'*F V+r*(3*L e V)+3*(2*tr e P V)=0) :
    3*L e (mix P r V)= -r'*r*F V := by
  rw [expandL,te]
  linear_combination r*dr

theorem slope [IsDomain R] (te : L e P=0) (tv : L V P=0)
    (v : V = mix u s e)
    (hr : r*F V+3*L P V=0)
    (dr : r'*F V+r*(3*L e V)+3*(2*tr e P V)=0)
    (ht : L u (mix P r V)=t*L e (mix P r V))
    (unit : r*F V ≠ 0) : r'*(s+t)+r=0 := by
  have j := alongV tv hr
  have k : L V (mix P r V)=(s+t)*L e (mix P r V) := by
    have h := linearL u e (mix P r V) s
    rw [← v,ht] at h
    linear_combination h
  rw [k] at j
  apply mul_left_cancel₀ unit
  linear_combination (s+t)*alongE te dr-j

theorem Q_center (v : V = mix u s e) (h₀ : L P (mix u s₀ e)=0) :
    L P V=(s-s₀)*(2*tr e P V-(s-s₀)*L P e) := by
  have eq : mix u s₀ e = mix V (s₀-s) e := by
    ext i
    simp [mix,v]
    ring
  rw [eq,expandL,show tr P V e=tr e P V by simp [tr];ring] at h₀
  linear_combination h₀

theorem slope_expansion (v : V = mix u s e) (h₀ : L P (mix u s₀ e)=0)
    (hr : r*F V+3*L P V=0)
    (dr : r'*F V+r*(3*L e V)+3*(2*tr e P V)=0)
    (st : r'*(s+t)+r=0) :
    r'*(F V)^2*(t+s₀+2*(s-s₀)) =
    3*(s-s₀)^2*((2*tr e P V-(s-s₀)*L P e)*(3*L e V)-F V*L P e) := by
  have h := Q_center v h₀
  rw [h] at hr
  linear_combination (F V)^2*st+(s-s₀)*F V*dr-(F V+(s-s₀)*(3*L e V))*hr

theorem pole (v : V = mix u s e) (h₀ : L P (mix u s₀ e)=0)
    (te : L e P=0) (hr : r*F V+3*L P V=0)
    (dr : r'*F V+r*(3*L e V)+3*(2*tr e P V)=0)
    (st : r'*(s+t)+r=0) :
    let w := 2*tr e P V-(s-s₀)*L P e
    3*L e (mix P r V) = 3*(s-s₀)*r'*w ∧
    r'*F V*(t+s₀)=(s-s₀)*(3*w-r'*F V) := by
  have h := Q_center v h₀
  rw [h] at hr
  constructor
  · linear_combination alongE te dr-r'*hr
  · linear_combination F V*st-hr

#print axioms level
#print axioms slope
#print axioms slope_expansion
#print axioms pole

end ThreeCubesResearch.FX.Moving.Curve
