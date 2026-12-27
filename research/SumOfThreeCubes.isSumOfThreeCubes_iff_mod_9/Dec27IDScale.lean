import Dec27IDSextic
import Dec27MxSupport

/-! Clearing a linear denominator in the variable of the sextic section. -/
namespace ThreeCubesResearch.ID.Sextic.Scale

section Polynomial
variable {A : Type*} [CommRing A]

def M (e w k : A) := (e*w+1)^3 + 3*e*k - 2
def H (w k : A) := k^2 + k*w + w^2
def R (e w k : A) :=
  k * H w k - (e*w) * ((e*w+1)^2 * w^3 + 2*k*w^2)
def E (e w k : A) := (e*k + e*w + 1) * R e w k + 3*(e*w)*w * H w k
def Q (e w k : A) :=
  e*k^3 + 2*k^2*(e*w) - 3*k^2 - 4*k*w*(e*w)^2 - 3*k*w*(e*w) - 3*k*w -
    w^2*((e*w)^4 + 4*(e*w)^3 + 6*(e*w)^2 + 3)
def L (e w k : A) :=
  -k^2*(e*w) - k^2 - k*w*(e*w)^2 + 3*k*w*(e*w) - 2*k*w +
    w^2*(2*(e*w)^3 + 4*(e*w)^2 + 2*(e*w) - 3)
def P (e w k : A) := Q e w k * R e w k + 3*(e*w)*w^3 * L e w k
def B (e w k : A) := 9*(e*w)*M e w k*w^5 - P e w k
def C (e w k : A) := 3*M e w k*w^2 * R e w k
def F (e w k : A) := 3*w^2 * E e w k

theorem specialize (e w h : A) :
    M e w (w*h) = level (e*w) h ∧ R e w (w*h) = w^3 * ratio (e*w) h ∧
    E e w (w*h) = w^3 * den (e*w) h ∧ P e w (w*h) = w^5 * X (e*w) h := by
  simp only [M,E,P,Q,L,R,H,level,X,den,ratio,aux]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 4500000 in
theorem scaledSquare (e w k : A) :
    (E e w k)^3 = (M e w k)^2 * (R e w k)^3 + e * ((P e w k)^2 -
      9*(e*w)*M e w k*w^5*P e w k + 27*(e*w)^2*(M e w k)^2*w^10) := by
  simp only [M,E,P,Q,L,R,H]
  ring

theorem identity (e w k : A) :
    (P e w k)^3 + (B e w k)^3 + (C e w k)^3 = M e w k * (F e w k)^3 := by
  unfold B C F
  rw [mul_pow (3*w^2) (E e w k), scaledSquare]
  ring

/-- Univariate polynomial in the level after clearing the denominator of h. -/
def axis (v n : A) :=
  let t := n + 2 - (v+1)^3
  (t + 3*(v+1)) *
    (t*(t^2+3*v*t+9*v^2) - 9*v^3 * (3*v*(v+1)^2+2*t)) +
    27*v^2*(t^2+3*v*t+9*v^2)

theorem axis_eval (e w k : A) : axis (e*w) (M e w k) = 81*e^3 * E e w k := by
  simp only [axis,M,E,R,H]
  ring

end Polynomial

#print axioms specialize
#print axioms identity
#print axioms axis_eval

end ThreeCubesResearch.ID.Sextic.Scale
