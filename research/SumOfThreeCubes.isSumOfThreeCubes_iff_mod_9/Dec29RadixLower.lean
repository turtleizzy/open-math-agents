import Dec29RadixWeights

/-! A quantitative obstruction to short linear combinations of two squared residues. -/
namespace ThreeCubesResearch.Radix

open XS
variable {x y : Digits 2} {a b : ℚ} {p r : ℕ} {c d h : ℤ}

theorem num_mod (hx : (a:ℚ_[2])=x.point (dvd_refl 2)) (r : ℕ) :
    (2:ℤ)^r ∣ a.num-x.val r*a.den := by
  have e : (a.num:ℤ_[2]) = x.lim (dvd_refl 2)*a.den := by
    apply PadicInt.ext
    push_cast
    change (a.num:ℚ_[2]) = x.point (dvd_refl 2)*a.den
    rw [←hx]
    exact_mod_cast a.mul_den_eq_num.symm
  have u := congrArg (PadicInt.toZModPow r) e
  rw [map_intCast,map_mul,map_natCast,x.read _ le_rfl] at u
  have v : (↑(2^r:ℕ):ℤ) ∣ a.num-x.val r*a.den :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact sub_eq_zero.mpr u)
  simpa using v

def height (a b : ℚ) : ℤ :=
  |a.num^2*(b.den:ℤ)^2| +|b.num^2*(a.den:ℤ)^2| +|((a.den:ℤ)*b.den)^2|

theorem clear_mod (hx : (a:ℚ_[2])=x.point (dvd_refl 2))
    (hy : (b:ℚ_[2])=y.point (dvd_refl 2))
    (e : (2:ℤ)^r ∣ c*x.val r^2+d*y.val r^2-h) :
    (2:ℤ)^r ∣ c*(a.num^2*(b.den:ℤ)^2)+d*(b.num^2*(a.den:ℤ)^2)-h*((a.den:ℤ)*b.den)^2 := by
  obtain ⟨u,gu⟩ := num_mod hx r
  obtain ⟨v,gv⟩ := num_mod hy r
  obtain ⟨t,gt⟩ := e
  refine ⟨c*(b.den:ℤ)^2*(a.num+x.val r*a.den)*u+d*(a.den:ℤ)^2*(b.num+y.val r*b.den)*v+
    ((a.den:ℤ)*b.den)^2*t,?_⟩
  linear_combination c*(b.den:ℤ)^2*(a.num+x.val r*a.den)*gu+
    d*(a.den:ℤ)^2*(b.num+y.val r*b.den)*gv+((a.den:ℤ)*b.den)^2*gt

theorem coeff_bound (A B D c d h : ℤ) :
    |c*A+d*B-h*D| ≤ (|A| +|B| +|D|)*(|c| +|d| +|h|) := by
  refine (abs_sub _ _).trans ?_
  have e := abs_add_le (c*A) (d*B)
  rw [abs_mul,abs_mul] at e
  rw [abs_mul]
  nlinarith [mul_nonneg (abs_nonneg A) (abs_nonneg d),mul_nonneg (abs_nonneg A) (abs_nonneg h),
    mul_nonneg (abs_nonneg B) (abs_nonneg c),mul_nonneg (abs_nonneg B) (abs_nonneg h),
    mul_nonneg (abs_nonneg D) (abs_nonneg c),mul_nonneg (abs_nonneg D) (abs_nonneg d)]

theorem lower (hx : (a:ℚ_[2])=x.point (dvd_refl 2))
    (hy : (b:ℚ_[2])=y.point (dvd_refl 2)) (hp : p.Prime)
    (bad : p ∣ a.den ∨ p ∣ b.den) (w : Weights p c d)
    (e : (2:ℤ)^r ∣ c*x.val r^2+d*y.val r^2-h) :
    (2:ℤ)^r ≤ height a b*(|c| +|d| +|h|) := by
  have dv := clear_mod hx hy e
  refine le_trans (Int.le_of_dvd (abs_pos.mpr ?_) ((dvd_abs ..).mpr dv)) (coeff_bound _ _ _ _ _ _)
  intro eq
  have rat : c*a^2+d*b^2=(h:ℚ) := by
    apply mul_right_cancel₀ (show ((a.den:ℚ)*b.den)^2 ≠ 0 by
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast a.den_ne_zero)
        (by exact_mod_cast b.den_ne_zero)))
    have u := congrArg (fun i : ℤ => (i:ℚ)) eq
    push_cast at u
    rw [←a.mul_den_eq_num,←b.mul_den_eq_num] at u
    linear_combination u
  exact (not_or.mpr (w.no_den hp rat)) bad

#print axioms num_mod
#print axioms clear_mod
#print axioms lower

end ThreeCubesResearch.Radix
