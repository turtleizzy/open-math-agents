import Dec28CycloAux

/-! Uniform bounds for three-term polynomials by the squares of their coefficients. -/
namespace ThreeCubesResearch.CycloGap

def weight (a b c : ℤ) := 3*(a^2+b^2+c^2)

variable {a b c X Y Z M P D p r : ℤ}

theorem dot (a b c : ℤ) (x : X^2≤M) (y : Y^2≤M) (z : Z^2≤M) :
    (a*X+b*Y+c*Z)^2 ≤ weight a b c*M := by
  have t (u v w : ℤ) : (u+v+w)^2 ≤ 3*(u^2+v^2+w^2) := by
    nlinarith only [sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u)]
  refine (t _ _ _).trans ?_
  simp only [mul_pow]
  unfold weight
  rw [mul_assoc 3,add_mul,add_mul]
  gcongr

theorem one_sq {x : ℤ} (h : x≠0) : 1≤x^2 := by have := sq_pos_of_ne_zero h;omega

theorem quadratic (h : p≠0) (a b c : ℤ) :
    (a+b*p+c*p^2)^2 ≤ weight a b c*p^4 := by
  have he : 1≤p^2 := one_sq h
  have u : p^2≤p^4 := by
    simpa [←pow_mul] using pow_le_pow_right₀ he (by decide : 1≤2)
  simpa [←pow_mul] using dot (X:=1) a b c
    (show (1:ℤ)^2≤p^4 from by simpa using he.trans u) u
      (show (p^2)^2≤p^4 by rw [←pow_mul])

theorem F_lower (P p : ℤ) (h : D≠0) : p^4≤4*F P D p^2 := by
  have b : p^2 ≤ D^2*p^2 := le_mul_of_one_le_left (sq_nonneg _) (one_sq h)
  have q : p^2≤2*F P D p := by
    unfold F
    nlinarith only [b,sq_nonneg (2*P+D*p),sq_nonneg (D*p)]
  rw [show p^4=(p^2)^2 by ring,show 4*F P D p^2=(2*F P D p)^2 by ring]
  gcongr

#print axioms F_lower

end ThreeCubesResearch.CycloGap
