import FailureCoordinateFibers

/-! Algebraic parts of the small-ratio bounds for prime denominator witnesses. -/
namespace ThreeCubesResearch.FailureProjectiveRatios

def ex (u v w : ℚ) : ℚ := -4*(u*v+v*w+w*u)
def ey (u v w : ℚ) : ℚ := 4*(u-v)*(v-w)*(w-u)

theorem mordell (u v w : ℚ) (hs : u+v+w=0) :
    (ey u v w)^2 = (ex u v w)^3-432*(u*v*w)^2 := by
  have hw : w = -(u+v) := by linarith
  rw [hw]
  unfold ex ey
  ring

theorem cubic_fiber (u v w T : ℚ) (hs : u+v+w=0) :
    (T-u)*(T-v)*(T-w) = T^3-(ex u v w/4)*T-u*v*w := by
  have hw : w = -(u+v) := by linarith
  rw [hw]
  unfold ex
  ring

def term (c t k z D : ℚ) : ℚ := c*t^3/(k*z*D)

theorem normalized_diagonal (c n k z D : ℚ) (hk : k≠0) (hz : z≠0) (hD : D≠0)
    (h : c*k^3+z^3=n*D^3) :
    term c k k z D + term 1 z k z D + term (-n) D k z D = 0 ∧
    term c k k z D * term 1 z k z D * term (-n) D k z D = -c*n := by
  unfold term
  constructor
  · field_simp [hk,hz,hD]
    linear_combination h
  · field_simp [hk,hz,hD]

theorem ratio_recover (c n k z D : ℚ) (hk : k≠0) (hz : z≠0) (hD : D≠0) (hn : n≠0) :
    term c k k z D / term (-n) D k z D = -(c/n) * (k/D)^3 ∧
    term 1 z k z D / term (-n) D k z D = -(1/n) * (z/D)^3 := by
  unfold term
  constructor <;> field_simp [hk,hz,hD,hn]

theorem recover_by_slope (c n k z D k' z' D' : ℚ) (hn : n≠0) (hk : k≠0) (hk' : k'≠0)
    (h : c*k^3+z^3=n*D^3) (h' : c*k'^3+z'^3=n*D'^3)
    (hr : z/k=z'/k') : D/k=D'/k' := by
  apply (show Odd 3 by decide).pow_injective
  have e : z*k'=z'*k := (div_eq_div_iff hk hk').mp hr
  have e' := congrArg (fun t : ℚ => t^3) e
  field_simp [hk,hk']
  apply mul_left_cancel₀ hn
  linear_combination -k'^3*h+k^3*h'+e'

theorem cubic_approx (a t : ℝ) (ha : a≠0) :
    |a-t| ≤ 4*|a^3-t^3|/(3*a^2) := by
  have pos : 0 < 3*a^2 := by positivity
  have p : 0≤a^2+a*t+t^2 := by nlinarith [sq_nonneg (a+t),sq_nonneg a,sq_nonneg t]
  have e : a^3-t^3=(a-t)*(a^2+a*t+t^2) := by ring
  rw [le_div_iff₀ pos, e, abs_mul, abs_of_nonneg p]
  have q : 3*a^2≤4*(a^2+a*t+t^2) := by nlinarith [sq_nonneg (a+2*t)]
  linarith only [mul_le_mul_of_nonneg_left q (abs_nonneg (a-t))]

#print axioms mordell
#print axioms cubic_fiber
#print axioms normalized_diagonal
#print axioms ratio_recover
#print axioms recover_by_slope
#print axioms cubic_approx

end ThreeCubesResearch.FailureProjectiveRatios
