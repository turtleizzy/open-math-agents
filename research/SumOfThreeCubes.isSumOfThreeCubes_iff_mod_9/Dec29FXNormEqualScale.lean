import Dec29FXNormEqual

/-! Scale and defect estimates for Dec29FXNormEqual. -/
namespace ThreeCubesResearch.FX.NormEqual
noncomputable section

def exponent (r : ℝ) :=
  max ((9+3*r)/20) (max ((15+15*r)/38) (1/3+r/2))

def tangent (b r : ℝ) := max 0 (7*b/45-r/3)

theorem errors {b r : ℝ} (h : exponent r ≤ b) :
    1 ≤ 2*(8*b/15)+b+tangent b r ∧
    1 ≤ 8*b/15+2*(b-r/2-tangent b r) ∧
    1 ≤ 3*(b-r/2-tangent b r) := by
  simp only [exponent,max_le_iff] at h
  unfold tangent
  rw [max_def]
  split <;> (refine ⟨?_,?_,?_⟩ <;> linarith)

theorem endpoints :
    6+72*exponent 0=192/5 ∧ 6+72*exponent 1=66 ∧
      (∀ r : ℝ, r ≤ 1 → 6+72*exponent r ≤ 66) := by
  refine ⟨by norm_num [exponent,max_def],by norm_num [exponent,max_def],?_⟩
  intro r h
  simp only [exponent,max_def]
  split_ifs <;> linarith

theorem crt_length {e d r : ℝ} (d0 : 0 < d) (h : 300*d < e) :
    1+12*(3*d+exponent r) < (6+e+72*exponent r)/6 := by linarith

def Q (x y : ℝ) := x^2-x*y+y^2

theorem residual {n z h a b : ℝ} (e : n=z^3+h*Q (-z*a) (-z*b)) :
    (h-(-z*a-z*b))*z^2*Q a b = n+z^3*(P a b-1) := by
  rw [e]
  unfold Q P
  ring

theorem defect {n z h a b C D : ℝ} (e : n=z^3+h*Q (-z*a) (-z*b))
    (hz : z ≠ 0) (c : C ≤ Q a b) (cp : 0 < C)
    (d : |P a b-1| ≤ D) :
    |h-(-z*a-z*b)| ≤ (|n|+|z|^3*D)/(z^2*C) := by
  apply (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero hz) cp)).mpr
  have q := congrArg abs (residual e)
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg z),
      abs_of_pos (cp.trans_le c)] at q
  calc
    _ ≤ |h-(-z*a-z*b)| *(z^2*Q a b) := by gcongr
    _ = |n+z^3*(P a b-1)| := by rw [← mul_assoc];exact q
    _ ≤ |n| + |z^3*(P a b-1)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul,abs_pow];gcongr

#print axioms errors
#print axioms endpoints
#print axioms crt_length
#print axioms residual
#print axioms defect
end
end ThreeCubesResearch.FX.NormEqual
