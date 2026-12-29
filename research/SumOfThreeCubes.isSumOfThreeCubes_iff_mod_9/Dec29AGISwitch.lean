import Dec29AGIChoice
import Dec29AGIPencil

/-! Polynomial portion of the inert-prime switch. -/
namespace ThreeCubesResearch.AGI.Switch
open Choice
variable {R : Type*} [CommRing R]

theorem form {A K M v w : R} (hw : 3*A*w = A*(v^3+3*v^2-1)-3*K-M) :
    X A K v w ^2 - X A K v w * Y A K v w + Y A K v w ^2 =
      -A * Z A K v w ^3 - M*K^3 := by
  unfold X Y Z
  linear_combination K^3 * hw

def G (A M V t : R) := A*(t^2+3)^2-8*A*V*t*(t^2+3)-48*A*V^2+64*M*(V+t)
def D (A M V t : R) := A*(t^3+3*t-6*V*(t^2+1))+16*M

theorem quadratic {A K v w V b : R}
    (hb : A*w = b-K) :
    let r := v*(v+1)
    let L := A*(2*v+1+V-r)+2*b
    let C := A^2*r^2 - A*r*b + b^2
    A*(Z A K v w+K*V) = -K^2+L*K-C := by
  intro r L C
  dsimp [L,C,r,Z]
  linear_combination (A*v*(v+1)-A*w-b+K)*hb

theorem discriminant {A M v V b : R}
    (hb : 3*b = A*(v^3+3*v^2-1)-M) :
    let r := v*(v+1)
    let L := A*(2*v+1+V-r)+2*b
    let C := A^2*r^2 - A*r*b + b^2
    48*(L^2-4*C) = -A*G A M V (2*v+1) := by
  intro r L C
  dsimp [L,C,r,G]
  linear_combination 64*A*(V+2*v+1)*hb

variable [IsDomain R]

theorem separable [NeZero (3 : R)] [NeZero (2 : R)]
    {A M V t : R} (ha : A ≠ 0) (hg : G A M V t = 0) (hd : D A M V t = 0) :
    3*A*V-A-4*M = 0 ∨ 3*A*V+A-4*M = 0 ∨ A*V^3 = M := by
  unfold G at hg
  unfold D at hd
  have h : (t-1)*(t+1)*(t^2-4*V*t+3-8*V^2) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (NeZero.ne (3:R))) ha)
    linear_combination hg-4*(V+t)*hd
  rcases mul_eq_zero.mp h with he|he
  · rcases mul_eq_zero.mp he with h1|h1
    · left
      rw [sub_eq_zero.mp h1] at hd
      apply mul_left_cancel₀ (pow_ne_zero 2 (NeZero.ne (2:R)))
      linear_combination -hd
    · right; left
      rw [eq_neg_of_add_eq_zero_left h1] at hd
      apply mul_left_cancel₀ (pow_ne_zero 2 (NeZero.ne (2:R)))
      linear_combination -hd
  · right; right
    apply mul_left_cancel₀ (pow_ne_zero 4 (NeZero.ne (2:R)))
    linear_combination (A*t-2*A*V)*he-hd

/-- A common zero forces a linear constraint and a prime from a fixed finite list. -/
theorem constraint [NeZero (3 : R)] {A K M v w z : R} (hk : K ≠ 0) (hm : M ≠ 0)
    (hz : A*z^3 = -M)
    (hr : K*(2*v+1-z) = A*((v*(v+1))^2-v*(v+1)*w+w^2))
    (hx : A*((z+v+1)*v*(v+1)-w) = 2*K)
    (hy : A*(v*(v+1)+(z+v)*w) = K) :
    M*(2*v+1) = (M-K)*z ∧ (K^2-6*M*K-3*M^2)^3 + 27*M^4*A^2 = 0 := by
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
  have hv : M*(2*v+1) = (M-K)*z := by
    rw [hq] at hb
    apply mul_left_cancel₀ (NeZero.ne (3 : R))
    linear_combination 3*(2*v+1-z)*hz-z*hb
  have he : (K^2-6*M*K-3*M^2)*z^2 = -3*M^2 := by
    dsimp [q] at hq
    linear_combination 4*M^2*hq - (M*(2*v+1)+(5*M-K)*z)*hv
  refine ⟨hv, ?_⟩
  have hf := congrArg (fun x : R => x^3) he
  have hg := congrArg (fun x : R => x^2) hz
  apply mul_left_cancel₀ (pow_ne_zero 2 hm)
  linear_combination A^2*hf-(K^2-6*M*K-3*M^2)^3*hg

#print axioms form
#print axioms quadratic
#print axioms discriminant
#print axioms separable
#print axioms constraint
end ThreeCubesResearch.AGI.Switch
