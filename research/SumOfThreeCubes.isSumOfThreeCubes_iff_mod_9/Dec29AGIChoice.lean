import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Avoiding the inert prime factors in the auxiliary choice of t. -/
namespace ThreeCubesResearch.AGI.Choice

variable {R : Type*} [CommRing R]

def Z (A K v w : R) := K*(2*v+1) - A*((v*(v+1))^2-v*(v+1)*w+w^2)
def X (A K v w : R) := A*((Z A K v w+K*(v+1))*v*(v+1)-K*w)-2*K^2
def Y (A K v w : R) := A*(K*v*(v+1)+(Z A K v w+K*v)*w)-K^2

/-- Specialized version of CubeNormLift, written in integral coefficients. -/
theorem form {A K v w : R} (hw : 3*A*w = A*(v^3+3*v^2-1)-3*(K+1)) :
    X A K v w ^2 - X A K v w * Y A K v w + Y A K v w ^2 =
      -A * Z A K v w ^3 - 3*K^3 := by
  unfold X Y Z
  linear_combination K^3 * hw

variable [IsDomain R]

/-- A common zero forces a linear constraint and a prime from a fixed finite list. -/
theorem constraint [NeZero (3 : R)] {A K v w z : R} (hk : K ≠ 0)
    (hz : A*z^3 = -3)
    (hr : K*(2*v+1-z) = A*((v*(v+1))^2-v*(v+1)*w+w^2))
    (hx : A*((z+v+1)*v*(v+1)-w) = 2*K)
    (hy : A*(v*(v+1)+(z+v)*w) = K) :
    3*(2*v+1) = (3-K)*z ∧ (K^2-18*K-27)^3 + 2187*A^2 = 0 := by
  let q := (z+v)^2 + (z+v) + 1
  have ha : A*v*(v+1)*q = K*(2*z+2*v+1) := by
    dsimp [q]
    linear_combination (z+v) * hx + hy
  have hb : A*(2*v+1-z)*q = 3*K := by
    apply mul_left_cancel₀ hk
    have hc : (A*((z+v+1)*v*(v+1)-w))^2 -
        A*((z+v+1)*v*(v+1)-w) * (A*(v*(v+1)+(z+v)*w)) +
        (A*(v*(v+1)+(z+v)*w))^2 = 3*K^2 := by
      rw [hx,hy]
      ring
    dsimp [q]
    linear_combination hc+A*((z+v)^2+(z+v)+1)*hr
  have hq : q = 3*z^2 := by
    apply mul_left_cancel₀ hk
    dsimp [q] at *
    linear_combination v*(v+1)*hb-(2*v+1-z)*ha
  have hv : 3*(2*v+1) = (3-K)*z := by
    rw [hq] at hb
    apply mul_left_cancel₀ (NeZero.ne (3 : R))
    linear_combination 3*(2*v+1-z)*hz-z*hb
  have he : (K^2-18*K-27)*z^2 = -27 := by
    dsimp [q] at hq
    linear_combination 36*hq + (K*z-6*v-15*z-3)*hv
  refine ⟨hv, ?_⟩
  have hf := congrArg (fun x : R => x^3) he
  have hg := congrArg (fun x : R => x^2) hz
  apply mul_left_cancel₀ (pow_ne_zero 2 (NeZero.ne (3 : R)))
  linear_combination A^2*hf-(K^2-18*K-27)^3*hg

#print axioms form
#print axioms constraint
end ThreeCubesResearch.AGI.Choice
