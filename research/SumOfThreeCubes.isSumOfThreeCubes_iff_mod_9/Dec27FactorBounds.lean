import Dec27FactorLattice

/-! Size bounds on the coordinates in the row-factor lattice. -/
namespace ThreeCubesResearch.FactorLattice
open ID.Divisor

variable {s z x p q a b : ℤ}

theorem bounds (hs : 0 < s) (hz : -s ≤ z) (hz' : 2*z ≤ -s)
    (hx : 0 ≤ x) (hy : x ≤ s) :
    s^3 ≤ row s z x ∧ |A s z x| ≤ 3*s^2 ∧ |B s z x| ≤ 3*s^2 ∧
      |s-2*z| ≤ 3*s^2 ∧ |z| ≤ 3*s^2 := by
  have hu : z≤0 := by omega
  have hs2 : s ≤ s^2 := by nlinarith
  have hx2 : x^2 ≤ s^2 := pow_le_pow_left₀ hx hy _
  have hy2 : (s-x)^2 ≤ s^2 :=
    pow_le_pow_left₀ (by omega : 0 ≤ s-x) (by omega : s-x ≤ s) _
  have hz2 : z^2 ≤ s^2 := by nlinarith
  unfold row A B
  refine ⟨?_,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · have ht := mul_le_mul_of_nonneg_left (show s ≤ x-2*z by omega) (sq_nonneg s)
    have hj : 0 ≤ 3*z^2*(s-z) := by
      have h : 0 < s-z := by omega
      positivity
    linarith only [ht,hj]
  · nlinarith [mul_nonneg hs.le (show 0 ≤ x-z by omega)]
  · nlinarith [mul_le_mul_of_nonneg_left (show x-z ≤ 2*s by omega) hs.le]
  · nlinarith [sq_nonneg (s-x)]
  · nlinarith
  · omega
  · omega

theorem inverse_bound {d r u v : ℤ}
    (hs : 0 < s) (hd : s^3 ≤ d) (hu : |u| ≤ 3*s^2) (hv : |v| ≤ 3*s^2)
    (he : d*r=u*a-v*b) : |s*r| ≤ 3*(|a|+|b|) := by
  have hpos : 0 < d := (pow_pos hs 3).trans_le hd
  apply le_of_mul_le_mul_left _ (pow_pos hs 2)
  calc
    s^2*|s*r| = s^3*|r| := by rw [abs_mul,abs_of_pos hs]; ring
    _ ≤ d*|r| := mul_le_mul_of_nonneg_right hd (abs_nonneg r)
    _ = |u*a-v*b| := by rw [←he,abs_mul,abs_of_pos hpos]
    _ ≤ |u*a|+|v*b| := abs_sub _ _
    _ ≤ 3*s^2*|a|+3*s^2*|b| := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hv (abs_nonneg _))
    _ = s^2*(3*(|a|+|b|)) := by ring

theorem mark_bound {w : ℤ} (hp : |s*p| ≤ 3*w) (hq : |s*q| ≤ 3*w) :
    |s^3*mark p q| ≤ 243*w^3 := by
  have h : |(s*p)^2-(s*p)*(s*q)+(s*q)^2| ≤ 3*(3*w)^2 := by
    have hp2 := pow_le_pow_left₀ (abs_nonneg _) hp 2
    have hq2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
    have hpp := mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
    have hmul := abs_sub ((s*p)^2) ((s*p)*(s*q))
    rw [abs_pow,abs_mul (s*p) (s*q)] at hmul
    apply le_trans (abs_add_le _ _)
    rw [abs_pow]
    linarith only [hmul,hp2,hq2,hpp]
  rw [show s^3*mark p q=3*(s*q)*((s*p)^2-(s*p)*(s*q)+(s*q)^2) by unfold mark; ring,
    abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<3)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hq (by decide : (0:ℤ)≤3))
    h (abs_nonneg _) (by have := (abs_nonneg _).trans hq; linarith))
  exact le_of_eq (by ring)

#print axioms bounds
#print axioms inverse_bound
#print axioms mark_bound

end ThreeCubesResearch.FactorLattice
