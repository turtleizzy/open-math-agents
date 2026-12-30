import Dec30QCReturnExact

/-! Recovering one coordinate from the cubic level and its scaled gradient without choosing a square root. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

section
variable {R : Type} [CommRing R]

def component (n t x y z : R) := n^2*t^3+(n*x)^3-(n*y)^3-(n*z)^3

def numerator (n t x y z : R) :=
  component n t x y z ^ 2 + 4*n^2*t^3*(n*x)^3 - 4*(n*y)^3*(n*z)^3

def denominator (n t x y z : R) := 4*n*t^2*(n*x)*component n t x y z

def test (n x y z : R) := 2*((n*x)^3-(n*y)^3)*((n*x)^3-(n*z)^3)

theorem formula {n t x y z u v w : R} (e : u^3+v^3+w^3=n)
    (a : n*x=t*u^2) (b : n*y=t*v^2) (c : n*z=t*w^2) :
    numerator n t x y z=denominator n t x y z*u ∧
    test n x y z=component n t x y z*t^3*(u^3-v^3)*(u^3-w^3) := by
  unfold numerator denominator component test
  rw [a,b,c,← e]
  constructor <;> ring

end

theorem recovery {v : ℤ} (e : u^3+v^3+w^3 ≡ n [ZMOD (p:ℤ)^i])
    (a : n*x ≡ t*u^2 [ZMOD (p:ℤ)^i]) (b : n*y ≡ t*v^2 [ZMOD (p:ℤ)^i])
    (c : n*z ≡ t*w^2 [ZMOD (p:ℤ)^i]) :
    numerator n t x y z ≡ denominator n t x y z*u [ZMOD (p:ℤ)^i] ∧
    test n x y z ≡ component n t x y z*t^3*(u^3-v^3)*(u^3-w^3) [ZMOD (p:ℤ)^i] := by
  rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff] at e a b c
  rw [← Nat.cast_pow,← ZMod.intCast_eq_intCast_iff,← ZMod.intCast_eq_intCast_iff]
  unfold numerator denominator component test
  push_cast at e a b c ⊢
  exact formula e a b c

#print axioms formula
#print axioms recovery

end
end Return

end ThreeCubesResearch.QC
