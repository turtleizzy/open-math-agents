import Dec29ICNLine

/-! The tangent chart on AB(A+B)=C³+nH³, including its denominator at a boundary point. -/

namespace ThreeCubesResearch.ICN.Line

variable {R : Type*} [CommRing R]

def split (n a b c h : R) := a * b * (a+b) - n * h ^ 3 - c ^ 3
def grad (n a b c h x y z w : R) :=
  b * (2*a + b) * x + a * (a + 2*b) * y - 3*c^2*z - 3*n*h^2*w

theorem expand (n a b c h x y z w t s : R) :
    split n (t*a+s*x) (t*b+s*y) (t*c+s*z) (t*h+s*w) =
      t^3 * split n a b c h + t^2*s * grad n a b c h x y z w +
      t*s^2 * grad n x y z w a b c h + s^3 * split n x y z w := by
  unfold split grad
  ring

theorem tangent {n a b c h x y z w : R}
    (hp : split n a b c h = 0) (ht : grad n a b c h x y z w = 0) :
    let t := split n x y z w
    let s := grad n x y z w a b c h
    split n (t*a-s*x) (t*b-s*y) (t*c-s*z) (t*h-s*w) = 0 := by
  dsimp only
  simp only [sub_eq_add_neg, ← neg_mul]
  rw [expand,hp,ht]
  ring

theorem boundary (n a b c : R) :
    let x := a * (a + 2*b)
    let y := -(b * (2*a + b))
    grad n a b c 0 x y 0 1 = 0 ∧
      grad n x y 0 1 a b c 0 = -3 * (a*b*(a+b)) * quad a b := by
  dsimp only
  unfold grad quad
  constructor <;> ring

theorem axis (a b : R) :
    let α := b * (2*a + b)
    let β := a * (a + 2*b)
    α * β * (β-α) = a * b * (a+b) * diff a b := by
  dsimp only
  unfold diff
  ring

theorem toFermat (a b : R) :
    let E := a * b * (a + b)
    (9*E + diff a b)^3 + (9*E - diff a b)^3 = E * (6*quad a b)^3 := by
  dsimp only
  unfold diff quad
  ring

#print axioms tangent
#print axioms boundary
#print axioms axis
#print axioms toFermat

end ThreeCubesResearch.ICN.Line
