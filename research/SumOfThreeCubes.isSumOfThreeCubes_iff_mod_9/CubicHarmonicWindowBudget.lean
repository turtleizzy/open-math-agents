import CubicHarmonicChargedRows

/-! Absorbing the square-divisor and exceptional-slope tails decreases the
error by the inverse roughness parameter, despite the local-density factor. -/
noncomputable section
namespace ThreeCubesResearch.CubicHarmonicWindowBudget

theorem deletion (t Z : ℕ) (z2 : 2≤Z) (tz : Z≤t) :
    (3*t^11000+4*(8*(t^7000)^2/Z^7))*Z^2≤35*(t^7000)^2 := by
  have tp : 0<t := by omega
  have zp : 0<Z := by omega
  have pm : t^11000*Z^2≤(t^7000)^2 := by
    calc _≤t^11000*t^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tz _)
         _≤_ := by rw [←pow_add,←pow_mul];exact Nat.pow_le_pow_right tp (by decide)
  have sq : (8*(t^7000)^2/Z^7)*Z^2≤8*(t^7000)^2 := by
    calc _≤(8*(t^7000)^2/Z^7)*Z^7 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right zp (by decide))
         _≤_ := Nat.div_mul_le_self ..
  linarith only [pm,sq]

theorem absorb {t Z : ℕ} (z2 : 2≤Z) (tz : Z≤t) {V H W N D U ε : ℝ}
    (small : 88000000≤ε*Z) (main : 1≤(Z:ℝ)*V)
    (low : (t^7000:ℕ)^2*V*H≤80*N) (cover : N≤D+U)
    (gone : D≤((3*t^11000+4*(8*(t^7000)^2/Z^7):ℕ):ℝ))
    (normal : U≤63*((t^7000:ℕ)^2*V)*W+(13001*81:ℝ)*(t^7000:ℕ)^2/(t:ℝ)^2) :
    H≤5040*W+ε := by
  let X : ℝ := (t^7000:ℕ)
  let A := X^2*V
  have tp : 0<t := by omega
  have zr : 0<(Z:ℝ) := by exact_mod_cast (show 0<Z by omega)
  have tr : 0<(t:ℝ) := by exact_mod_cast tp
  have zt : (Z:ℝ)≤t := by exact_mod_cast tz
  have x0 : 0<X := by dsimp [X]; positivity
  have vp : 0<V := pos_of_mul_pos_right (by linarith only [main] : 0<(Z:ℝ)*V) zr.le
  have Apos : 0<A := mul_pos (sq_pos_of_pos x0) vp
  have dom : X^2≤(Z:ℝ)*A := by
    dsimp [A]
    linarith only [mul_le_mul_of_nonneg_left main (sq_nonneg X)]
  let F := (13001*81:ℝ)*X^2/(t:ℝ)^2
  have fb : F*(Z:ℝ)^2≤(13001*81:ℝ)*X^2 := by
    dsimp only [F]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (sq_pos_of_pos tr)).mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zr.le zt 2) (by positivity)
  have gb : D*(Z:ℝ)^2≤35*X^2 := by
    apply (mul_le_mul_of_nonneg_right gone (sq_nonneg (Z:ℝ))).trans
    dsimp only [X];exact_mod_cast deletion t Z z2 tz
  have err : (D+F)*(Z:ℝ)^2≤1100000*X^2 := by linarith only [gb,fb,sq_nonneg X]
  have near : (80*(D+F))*(Z:ℝ)^2 ≤ (ε*A)*(Z:ℝ)^2 := by
    linarith only [err,dom,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small Apos.le) zr.le]
  have cancel := (mul_le_mul_iff_left₀ (sq_pos_of_pos zr)).mp near
  change A*H≤80*N at low
  change U≤63*A*W+F at normal
  apply (mul_le_mul_iff_right₀ Apos).mp
  linarith only [low,cover,normal,cancel]

#print axioms absorb
end ThreeCubesResearch.CubicHarmonicWindowBudget
