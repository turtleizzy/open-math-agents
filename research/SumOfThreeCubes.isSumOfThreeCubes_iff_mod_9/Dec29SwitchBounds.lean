import Dec29ICNCenterBox

/-! Exact integer comparisons for the scalar coefficients and the determinant. -/
namespace ThreeCubesResearch.Switch

variable {X J Q R D Y F : ℤ}

theorem det_size (p : 6≤ X) (j : J≤ X) :
    6*J*(X^87491)^2*X^417521< X^592510 := by
  have x : 1< X := by omega
  have a : 6*J≤ X^2 := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left j (by decide : (0:ℤ)≤6)).trans
      (mul_le_mul_of_nonneg_right p (by omega))
  calc
    _ ≤ X^2*(X^87491)^2*X^417521 := by gcongr
    _ = X^592505 := by rw [←pow_mul,←pow_add,←pow_add]
    _ < _ := pow_lt_pow_right₀ x (by decide)

theorem reduce_den (x : 1< X) (y : 0< Y) (yr : Y≤ X) (p : 0< R) (l : R≤ X^121266)
    (b : 0< Q) (k : Q≤ X) (d : D^10 ≤ (R*Y)^11*Q^10) :
    D≤ R*X^12129 ∧ D≤ X^133395 := by
  have u : D≤ R*X^12129 := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ)≠0) (by positivity)
    calc
      _ ≤ (R*X)^11*X^10 := d.trans (by gcongr)
      _ = R^10*(R*X^21) := by ring
      _ ≤ R^10*(X^121266*X^21) := by gcongr
      _ ≤ _ := by
        rw [mul_pow R,←pow_mul,←pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x.le (by decide)) (by positivity)
  exact ⟨u,u.trans ((mul_le_mul_of_nonneg_right l (by positivity : 0≤ X^12129)).trans_eq
    (by rw [←pow_add]))⟩

theorem reduce_coeff (x : 1< X) (j : 1≤ J) (s : J≤ X) (p : 0< R)
    (dp : 0< D) (d : D≤ R*X^12129) (u : R*|F|≤2*J*D*X^417521) :
    |F|≤ X^429700 := by
  apply le_of_mul_le_mul_left _ p
  calc
    _ ≤ X*X*(R*X^12129)*X^417521 := u.trans (by gcongr;omega)
    _ = R*(X^2*X^12129*X^417521) := by rw [sq];ac_rfl
    _ ≤ _ := by
      rw [←pow_add,←pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x.le (by decide)) p.le

#print axioms det_size
#print axioms reduce_den
#print axioms reduce_coeff

end ThreeCubesResearch.Switch
