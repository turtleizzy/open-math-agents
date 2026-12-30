import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! Quadratic maps in three variables and the residual intersection on a line. -/

namespace ThreeCubesResearch.FX.Geiser

abbrev Triple (R : Type*) := Fin 3 → R

variable {R : Type*} [CommRing R]

def join (x y : Triple R) (s t : R) : Triple R := fun i => s*x i+t*y i
def trio (x y z : Triple R) (s t u : R) : Triple R := fun i => s*x i+t*y i+u*z i
def bracket (x y z : Triple R) : R :=
  x 0*(y 1*z 2-y 2*z 1) + x 1*(y 2*z 0-y 0*z 2) + x 2*(y 0*z 1-y 1*z 0)

def mixed (A : Triple R → Triple R) (x y : Triple R) : Triple R :=
  fun i => A (join x y 1 1) i - A x i - A y i

def quadratic (A : Triple R → Triple R) : Prop :=
  ∀ x y s t, A (join x y s t) = trio (A x) (mixed A x y) (A y) (s^2) (s*t) (t^2)

variable {A : Triple R → Triple R}

theorem paired (h : quadratic A) (x y : Triple R) (s t a d : R) :
    mixed A (join x y s t) (join x y a d) =
      trio (A x) (mixed A x y) (A y) (2*s*a) (s*d+t*a) (2*t*d) := by
  have e : join (join x y s t) (join x y a d) 1 1 = join x y (s+a) (t+d) := by
    funext i
    simp only [join]
    ring
  funext i
  rw [mixed,e,h x y (s+a) (t+d),h x y s t,h x y a d]
  simp only [trio]
  ring

theorem swap_frame (x y z : Triple R) (s t a d : R) :
    bracket (join x y s t) (join x y a d) z =
        (s*d-t*a)*bracket x y z := by
  simp only [join,bracket]
  ring

theorem last_three (x y u v w : Triple R) (a b c : R) :
    bracket x y (trio u v w a b c) =
      a*bracket x y u+b*bracket x y v+c*bracket x y w := by
  simp only [trio,bracket]
  ring

@[simp] theorem repeat_last (x y : Triple R) : bracket x y y = 0 := by
  simp only [bracket]
  ring

theorem cramer (x z B C : Triple R) (i : Fin 3) :
    bracket x z B * C i =
       bracket C z B * x i + bracket x C B * z i + bracket x z C * B i := by
  fin_cases i <;> simp [bracket] <;> ring

def b (A : Triple R → Triple R) (x : Triple R) : R :=
  bracket x (A x) (mixed A x (A x))

def c (A : Triple R → Triple R) (x : Triple R) : R :=
  bracket x (A x) (A (A x))

def psi (A : Triple R → Triple R) (x : Triple R) : Triple R :=
  join x (A x) (c A x) (-b A x)

theorem line (h : quadratic A) (x : Triple R) (s t : R) :
    bracket x (A x) (A (join x (A x) s t)) = t*(s*b A x + t*c A x) := by
  rw [h,last_three,repeat_last]
  unfold b c
  ring

def coef₁ (A : Triple R → Triple R) (x : Triple R) : R :=
  b A x * bracket (A (A x)) (A x) (mixed A x (A x))

def coef₂ (A : Triple R → Triple R) (x : Triple R) : R :=
  (c A x)^2 + b A x * bracket x (A (A x)) (mixed A x (A x))

theorem residual (h : quadratic A) (x : Triple R) :
    A (psi A x) = join x (A x) (coef₁ A x) (coef₂ A x) := by
  rw [psi,h]
  funext i
  simp only [trio,join,coef₁,coef₂,b,c]
  linear_combination (bracket x (A x) (mixed A x (A x))) *
      cramer x (A x) (mixed A x (A x)) (A (A x)) i

#print axioms paired
#print axioms cramer
#print axioms line
#print axioms residual
end ThreeCubesResearch.FX.Geiser
