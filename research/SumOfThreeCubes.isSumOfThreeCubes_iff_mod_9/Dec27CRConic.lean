import Dec27CRFixedSmooth

/-! An integral conic with one prime-power coefficient admits no
extra square-root branches below the indicated size threshold. -/

namespace ThreeCubesResearch.CR

variable {p P Q D c k V B : ℤ} {i : ℕ}

private theorem short_zero {x : ℤ} (hd : P ∣ x) (hsmall : |x| < P) : x=0 := by
  by_contra hn
  exact not_le.mpr hsmall (Int.le_of_dvd (abs_pos.mpr hn) (by simpa using hd))

theorem conic_square (hp : Prime p) (hpos : 0 < p) (hP : P=p^i)
    (hD : IsCoprime p D) (hk : ¬ p ∣ 2*k)
    (he : D*c^2+P*V^2=D*k^2+P*B) (hsmall : |c|+|k|<P) : V^2=B := by
  have hP0 : 0 < P := hP.symm ▸ pow_pos hpos i
  have hd : P ∣ (c-k)*(c+k) := by
    have hco : IsCoprime P D := by rw [hP];exact hD.pow_left
    apply hco.dvd_of_dvd_mul_left
    exact ⟨B-V^2,by linear_combination he⟩
  have heq : c^2=k^2 := by
    by_cases h1 : p ∣ c-k
    · have h2 : ¬ p ∣ c+k := by
        intro h
        exact hk (by rw [show 2*k=c+k-(c-k) by ring];exact dvd_sub h h1)
      have hco : IsCoprime P (c+k) := by
        rw [hP]
        exact (hp.coprime_iff_not_dvd.mpr h2).pow_left
      have hz := short_zero (hco.dvd_of_dvd_mul_right hd) ((abs_sub c k).trans_lt hsmall)
      rw [sub_eq_zero.mp hz]
    have hco : IsCoprime P (c-k) := by
      rw [hP]
      exact (hp.coprime_iff_not_dvd.mpr h1).pow_left
    have hz := short_zero (hco.dvd_of_dvd_mul_left hd) ((abs_add_le c k).trans_lt hsmall)
    linear_combination (c-k)*hz
  rw [heq] at he
  exact mul_left_cancel₀ hP0.ne' (add_left_cancel he)

theorem conic_size (hP : 0 < P) (hD : 0 < D)
    (he : D*c^2+P*V^2=D*k^2+P*B)
    (hsmall : 4*(D*k^2+P*B)<D*P^2) (hk : 2*|k|<P) : |c|+|k|<P := by
  have h1 : 4*c^2<P^2 := by
    apply lt_of_mul_lt_mul_left _ hD.le
    linarith only [he,hsmall,mul_nonneg hP.le (sq_nonneg V)]
  have h2 : 2*|c|<P := by
    by_contra! h
    have h3 := pow_le_pow_left₀ hP.le h 2
    rw [mul_pow,sq_abs] at h3
    linarith
  omega

#print axioms conic_square
#print axioms conic_size
end ThreeCubesResearch.CR
