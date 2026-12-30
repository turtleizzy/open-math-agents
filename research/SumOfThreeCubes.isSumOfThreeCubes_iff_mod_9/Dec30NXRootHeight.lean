import Dec30NXTrace

/-! A large pair difference bounds the cubic translation parameter. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Root
variable {n c Z t m₀ q R x A : ℤ}

theorem bound_t (hr : 1≤R) (hc : 4*|n| + 32*R^4<c)
    (nf : 4*n≠c^3) (lv : 4*n=4*x^3+c^3+3*c*A^2)
    (rt : 4*n-c^3=t^2*(t+3*x)) (sz : c^2≤R*|A|) :
    |t|^3 ≤ 2*R*c^2 := by
  have h32 : 0≤32*R^4 := by positivity
  have nz := abs_nonneg n
  have pc : 1≤c := by omega
  have c3 : c≤c^3 := le_self_pow₀ pc (by decide)
  have i : |4*n-c^3|≤2*c^3 := by
    exact abs_le.mpr (by constructor <;> linarith only [hc,h32,c3,le_abs_self n,neg_le_abs n,nz])
  have e : |t|^2 * |t+3*x|≤2*c^3 := by
    rw [←abs_pow,←abs_mul,←rt]
    exact i
  have a : 1≤|t+3*x| := by
    have h := right_ne_zero_of_mul (show t^2*(t+3*x)≠0 by rw [←rt];omega)
    have := abs_pos.mpr h
    omega
  have g : |t|^2≤2*c^3 := by nlinarith only [e,mul_le_mul_of_nonneg_left a (sq_nonneg |t|)]
  have s : 3*c*A^2≤4*|x|^3 := by
    have u := neg_le_abs (x^3)
    rw [abs_pow] at u
    linarith [le_abs_self n]
  have bl := pow_le_pow_left₀ (sq_nonneg _) sz 2
  rw [mul_pow,sq_abs] at bl
  have j : c^5 ≤ 2*R^2*|x|^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left bl (show 0≤c by omega),
      mul_le_mul_of_nonneg_left s (sq_nonneg R),
      show 0≤R^2*|x|^3 by positivity]
  have tx : |t| ≤ |x| := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ)≠0) (abs_nonneg _)
    apply le_of_mul_le_mul_left _ (show 0<4*R^4 by positivity)
    have d1 := pow_le_pow_left₀ (sq_nonneg _) g 3
    have d2 := pow_le_pow_left₀ (show 0≤c^5 by positivity) j 2
    have d3 : 32*R^4≤c := by omega
    nlinarith only [mul_le_mul_of_nonneg_left d1 (show 0≤4*R^4 by positivity),d2,
      mul_le_mul_of_nonneg_right d3 (show 0≤c^9 by positivity)]
  have it : 2*|x|≤|t+3*x| := by
    have f := abs_sub (t+3*x) t
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)] at f
    omega
  have ex : |x| * t^2 ≤ c^3 := by
    rw [sq_abs] at e
    nlinarith only [e,mul_le_mul_of_nonneg_left it (sq_nonneg t)]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0<c^5 by positivity)
  have d1 := pow_le_pow_left₀ (show 0 ≤ |x| * t^2 by positivity) ex 3
  rw [show (|t|^3)^2=t^6 by rw [←abs_pow,sq_abs];ring]
  nlinarith only [mul_le_mul_of_nonneg_left d1 (show 0≤2*R^2 by positivity),
    mul_le_mul_of_nonneg_right j (show 0≤t^6 by positivity),
    show 0≤R^2*c^9 by positivity]

#print axioms bound_t
end Root

end ThreeCubesResearch.NX
