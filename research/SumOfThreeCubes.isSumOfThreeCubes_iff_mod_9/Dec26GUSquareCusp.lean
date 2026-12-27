import Dec26GURecLines
import Dec26CuspLocal

/-! A square choice in the cubic index and an inverse with no divisions. -/
namespace ThreeCubesResearch.GUSquare
open CuspIndex

section
variable {R : Type*} [CommRing R]

def P (s F u v : R) := F*u^2-3*s*v^2
def D (s F u v w : R) := F*w-2*v*P s F u v
def T (s F u v w : R) := 2*u^2*P s F u v-3*s*v*w
def value (s F u v w : R) :=
  4*u^2*(P s F u v)^2-12*s*v*P s F u v*w+3*s*F*w^2

variable (s F u v w : R)

theorem cusp : cubicValue s (-F) v (-(u^2)) w= -value s F u v w := by
  unfold cubicValue value P
  ring

theorem expand : F*value s F u v w=4*(P s F u v)^3+3*s*(D s F u v w)^2 := by
  unfold value D P
  ring

theorem determinant :
    2*T s F u v w*P s F u v+3*s*w*D s F u v w=value s F u v w := by
  unfold T D value
  ring

theorem square :
    (T s F u v w)^2+3*s*P s F u v*w^2=u^2*value s F u v w := by
  unfold T value P
  ring

def B (u v w : R) := 3*(w^2-4*u^2*v*w-8*u^4*v^2)
def C (u v w : R) := 36*v^3*(w+u^2*v)

theorem quadratic :
    value s F u v w=4*u^6*F^2+B u v w*s*F+C u v w*s^2 := by
  unfold value P B C
  ring

theorem discriminant :
    (B u v w)^2-16*u^6*C u v w=9*w^3*(w-8*u^2*v) := by
  unfold B C
  ring

theorem pell :
    (8*u^6*F+B u v w*s)^2-w*(w-8*u^2*v)*(3*w*s)^2=16*u^6*value s F u v w := by
  rw [quadratic]
  linear_combination s^2*discriminant u v w

variable {s F u w} {x d t : R}

theorem inverse (hF : F=4*x^3+3*s*d^2) (h1 : 2*t*x+3*s*w*d=1)
    (h2 : t^2+3*s*x*w^2=u^2) :
    let v := 2*x^2*w-t*d
    P s F u v=x ∧ D s F u v w=d ∧ T s F u v w=t ∧ value s F u v w=1 := by
  intro v
  have hp : P s F u v=x := by
    unfold P v
    rw [hF,←h2]
    linear_combination x*(2*t*x+3*s*w*d+1)*h1
  have hd : D s F u v w=d := by
    rw [D,hp,hF]
    unfold v
    linear_combination d*h1
  have ht : T s F u v w=t := by
    rw [T,hp,←h2]
    unfold v
    linear_combination t*h1
  exact ⟨hp,hd,ht,by rw [←determinant,ht,hp,hd,h1]⟩

end

variable {n s u v w : ℤ}

theorem sound (h : value s (4*n-s^3) u v w=1) :
    ∃ x y z : ℤ, x+y=s ∧ n=x^3+y^3+z^3 ∧ IsCoprime (s^3-4*n) (2*z) := by
  apply (value_iff n s).mp
  refine ⟨v,-(u^2),w,?_⟩
  rw [←neg_sub,cusp,h]

#print axioms inverse
#print axioms sound
end ThreeCubesResearch.GUSquare
