import Dec27IDTraceAngular

/-! Control of the linear term in the norm congruence. -/
namespace ThreeCubesResearch.IDTraceNorm

variable {a b x y : ℤ}

theorem m_nonneg (a b : ℤ) : 0 ≤ m a b := by
  unfold m
  nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a-b)]

theorem q_nonneg (x y : ℤ) : 0 ≤ q x y := by
  unfold q
  nlinarith [sq_nonneg x,sq_nonneg y,sq_nonneg (x+y)]

theorem least_support (x y : ℤ) :
    |x| * q x y ≤ 2*|x*y*(x+y)| ∨ |y| * q x y ≤ 2*|x*y*(x+y)| ∨
      |x+y| * q x y ≤ 2*|x*y*(x+y)| := by
  have h' : ∀ d f : ℤ, |d|^3 ≤ |d*f| → |d| * (d^2+f) ≤ 2*|d*f| := by
    intro d f h
    rw [abs_mul,pow_succ,sq_abs] at h
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left (le_abs_self f) (abs_nonneg d)
    linarith
  rcases least x y (x+y) with h|h|h
  · left
    rw [show q x y=x^2+y*(x+y) by unfold q; ring]
    rw [mul_assoc] at h ⊢
    exact h' _ _ h
  · right; left
    rw [show q x y=y^2+x*(x+y) by unfold q; ring]
    rw [mul_comm x y,mul_assoc] at *
    exact h' _ _ h
  · right; right
    rw [show q x y=(x+y)^2+ -(x*y) by unfold q; ring]
    have v : |(x+y)* -(x*y)|=|x*y*(x+y)| := by rw [mul_neg,abs_neg,mul_comm]
    rw [←v] at h ⊢
    exact h' _ _ h

theorem bound_L (a b x y : ℤ) :
    |L a b x y| * q x y ≤ 2*m a b*|A a b x y| * q x y + 6*m a b*|x*y*(x+y)| := by
  have hm := m_nonneg a b
  have hq := q_nonneg x y
  have lin : ∀ u v : ℤ, u^2+3*v^2=4*m a b → |u| ≤ 2*m a b := by
    intro u v h
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [sq_abs]
    have r : m a b=0 ∨ 1 ≤ m a b := by omega
    rcases r with r|r
    · rw [r] at h ⊢
      nlinarith [sq_nonneg v]
    · nlinarith [sq_nonneg v]
  have aux : ∀ k l d : ℤ, L a b x y=k*A a b x y+3*l*d →
      |k| ≤ 2*m a b → |l| ≤ m a b → |d| * q x y ≤ 2*|x*y*(x+y)| →
      |L a b x y| * q x y ≤ 2*m a b*|A a b x y| * q x y + 6*m a b*|x*y*(x+y)| := by
    intro k l d e hk hl hd
    rw [e]
    have h := abs_add_le (k*A a b x y) (3*l*d)
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at h
    linear_combination q x y*h+|A a b x y| * q x y*hk+3*|d| * q x y*hl+3*m a b*hd
  rcases least_support x y with hx|hy|hs
  · apply aux (b-2*a) (a*(a-b)) x (by unfold L A; ring)
      (lin _ b (by unfold m; ring)) _ hx
    rw [abs_le]
    unfold m
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  · apply aux (a-2*b) (b*(b-a)) y (by unfold L A; ring)
      (lin _ a (by unfold m; ring)) _ hy
    rw [abs_le]
    unfold m
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]
  · apply aux (a+b) (-a*b) (x+y) (by unfold L A; ring)
      (lin _ (a-b) (by unfold m; ring)) _ hs
    rw [abs_le]
    unfold m
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

#print axioms bound_L
end ThreeCubesResearch.IDTraceNorm
