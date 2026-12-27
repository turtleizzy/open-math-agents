import Dec26FlexTransfer

/-! The residual of the simultaneous square and cube can have degree two.
Its discriminant is a sum of two products of small forms. -/
namespace ThreeCubesResearch.Branch

def A (M b t s : ℚ) : ℚ :=
  (b+M*t)^3 + 3*(M^2*b*t^3-4*M^2*t+4*M*b+b^3*t)*s +
  3*(2*M^2*t^2-M*b^2*t^3+b^3*t^2+2*b^2)*s^2 +
  (-2*M^2*t^3-12*M*b*t^2+8*M+b^3*t^3+6*b^2*t)*s^3

def B (M b t s : ℚ) : ℚ :=
  (b+M*t)^2 + 2*(-M*b*t^2+2*M+b^2*t)*s +
  (-4*M*t+b^2*t^2+4*b)*s^2

def V (M b t : ℚ) : ℚ := M*b*t^3-3*M*t+b

def W (M b t : ℚ) : ℚ := M^2*t^4+4*M*b*t^3-8*M*t+4*b

def low (M b t : ℚ) : ℚ := -3*(b+M*t)^3*V M b t

def mid (M b t : ℚ) : ℚ :=
  3*(-2*M^4*t^5+M^3*b^2*t^6-4*M^3*b*t^4-8*M^3*t^2+2*M^2*b^3*t^5-
  16*M^2*b^2*t^3+32*M^2*b*t-2*M*b^4*t^4+8*M*b^3*t^2-8*M*b^2-2*b^4*t)

def high (M b t : ℚ) : ℚ :=
  M^4*t^6+12*M^3*b*t^5+8*M^3*t^3-M^2*b^3*t^6+18*M^2*b^2*t^4-
  96*M^2*b*t^2+16*M^2-3*M*b^4*t^5-8*M*b^3*t^3+72*M*b^2*t-3*b^4*t^2-16*b^3

def residual (M b t r s : ℚ) : ℚ :=
  low M b t + mid M b t*s + (high M b t + 108*r^6)*s^2

def det (M b t r : ℚ) : ℚ :=
  3*b*(4*M^2-b^3)*W M b t ^ 3 + 1296*(b+M*t)^3*V M b t*r^6

set_option maxHeartbeats 1500000 in
theorem residual_eq (M b t r s : ℚ) :
    A M b t s ^ 2 - B M b t s ^ 3 =
      4*s*(s^3-M)*(residual M b t r s - 108*r^6*s^2) := by
  unfold A B residual low mid high V
  ring

set_option maxHeartbeats 1200000 in
theorem det_eq (M b t r : ℚ) :
    det M b t r = mid M b t ^ 2 - 4*low M b t*(high M b t+108*r^6) := by
  unfold det W low V mid high
  ring

theorem root_iff (M b t r s : ℚ) (h : low M b t≠0) :
    residual M b t r s = 0 ↔
    ∃ y : ℚ, y^2=det M b t r ∧ (y-mid M b t)*s=2*low M b t := by
  rw [det_eq]
  unfold residual
  constructor
  · intro e
    refine ⟨-(mid M b t)-2*(high M b t+108*r^6)*s,?_,?_⟩
    · linear_combination 4*(high M b t+108*r^6)*e
    · linear_combination -2*e
  · rintro ⟨y,e,f⟩
    apply mul_left_cancel₀ (show 4*low M b t≠0 from mul_ne_zero (by norm_num) h)
    linear_combination s^2*e - ((y+mid M b t)*s+2*low M b t)*f

#print axioms residual_eq
#print axioms det_eq
#print axioms root_iff

end ThreeCubesResearch.Branch
