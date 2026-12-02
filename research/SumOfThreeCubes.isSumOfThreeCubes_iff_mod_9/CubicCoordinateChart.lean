import Mathlib.Tactic

/-! Identities for cubic polynomial third coordinates. The parameter θ
satisfies θ³ = n. A second possible generator for its cubic number field is
β = θ + sθ², up to translation and rational scaling. -/

namespace ThreeCubesResearch.CubicCoordinateChart

variable {K : Type*} [Field K]

def minimal (n s t : K) : K := t^3 - 3*s*n*t - n*(1+n*s^3)

def recover (n s t : K) : K := (t - s*t^2 + 2*s^2*n)/(1-n*s^3)

def chart (n s a t : K) : K := recover n s t + a*minimal n s t

theorem minimal_at {θ n : K} (h : θ^3=n) (s : K) :
    minimal n s (θ+s*θ^2)=0 := by
  rw [←h]
  unfold minimal
  ring

theorem recover_at {θ n s : K} (h : θ^3=n) (hs : 1-n*s^3≠0) :
    recover n s (θ+s*θ^2)=θ := by
  unfold recover
  apply (div_eq_iff hs).2
  rw [←h]
  ring

theorem chart_at {θ n s : K} (h : θ^3=n) (hs : 1-n*s^3≠0) (a : K) :
    chart n s a (θ+s*θ^2)=θ := by
  simp [chart, minimal_at h, recover_at h hs]

theorem factor_at_zero (n a t : K) :
    let h := t+a*(t^3-n)
    n-h^3=(n-t^3)*(1+a*(h^2+h*t+t^2)) := by dsimp; ring

theorem residual_at_root {θ n : K} (h : θ^3=n) (a : K) :
    let u := θ+a*(θ^3-n)
    1+a*(u^2+u*θ+θ^2)=1+3*a*θ^2 := by dsimp; rw [h]; ring

/-- Norm of A+Bθ+Cθ² over the pure cubic field. -/
def normForm (n A B C : K) : K := A^3+n*B^3+n^2*C^3-3*n*A*B*C

theorem residual_norm (n a : K) :
    normForm n 1 0 (3*a)=1+n^2*(3*a)^3 := by unfold normForm; ring

theorem rational_two_cubes [CharZero K] {n a b : K} (ha : a≠0)
    (h : b^3=1+n^2*(3*a)^3) :
    (b/(3*a))^3+(-1/(3*a))^3=n^2 := by
  field_simp
  linear_combination h

end ThreeCubesResearch.CubicCoordinateChart
