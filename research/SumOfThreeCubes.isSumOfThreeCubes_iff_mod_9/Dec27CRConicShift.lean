import Dec27CRConic

/-! Split the row modulus U=P*Q at the fixed cofactor Q.
Translating by one fixed residue a leaves a prime-power
coefficient P in the conic. -/

namespace ThreeCubesResearch.CR

def ShiftConic (P Q z a k m c V : ℤ) : Prop :=
  12*Q*(P*Q+z)*c^2 + P*V^2 = P*(P*Q+2*z)^2 + 4*m - 108*a^2*k - 72*a*Q*k^2

variable {n M m p P Q U z k a B V c : ℤ} {i : ℕ}

theorem shift_conic_identity (hQ : 0 < Q)
    (hz : P*Q+z=3*(a+Q*k)) (hm : M=9*a^3+Q*m)
    (hb : 4*(3*M-z^3)=P*Q*((P*Q)^2+3*B)) :
    12*Q*(P*Q+z)*k^2 + P*B = P*(P*Q+2*z)^2 + 4*m - 108*a^2*k - 72*a*Q*k^2 := by
  have ez : z=3*(a+Q*k)-P*Q := by linarith
  rw [ez,hm] at hb
  rw [ez]
  apply mul_left_cancel₀ (show 3*Q ≠ 0 by positivity)
  linear_combination -hb

theorem conic_decode (ho : ¬ (2:ℤ) ∣ U)
    (he : 4*(n-z^3)=U*(U^2+3*V^2)) :
    ∃ x y : ℤ, x+y=U ∧ x^3+y^3+z^3=n := by
  have h : (2:ℤ) ∣ U*(U+V)^2 := by
    refine ⟨2*(n-z^3)+U*V*(U-V),?_⟩
    linear_combination -he
  obtain ⟨x,hx⟩ := Int.prime_two.dvd_of_dvd_pow ((Int.prime_two.dvd_or_dvd h).resolve_left ho)
  refine ⟨x,U-x,by ring,?_⟩
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -he - 3*U*(V+2*x-U)*hx

theorem conic_band (hP : 0 < P) (hQ : 0 < Q) (hL : P*Q ≤ 3*(P*Q+z))
    (hB : 2*B ≤ (P*Q)^2) (hk : 4*|k| ≤ P) :
    4*(12*Q*(P*Q+z)*k^2+P*B)<12*Q*(P*Q+z)*P^2 := by
  have h1 : 4*Q*(P*Q) ≤ 12*Q*(P*Q+z) := by
    linarith only [mul_le_mul_of_nonneg_left hL hQ.le]
  have h2 : 16*k^2 ≤ P^2 := by
    have h := pow_le_pow_left₀ (by positivity) hk 2
    rw [mul_pow,sq_abs] at h
    linarith only [h]
  have hD : 0 ≤ 12*Q*(P*Q+z) := le_trans (by positivity) h1
  linarith only [mul_le_mul_of_nonneg_left h2 hD,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg P),mul_le_mul_of_nonneg_left hB hP.le,
    show 0 < P^3*Q^2 by positivity]

theorem shift_conic_exact (hp : Prime p) (hp0 : 0 < p) (hP : P=p^i)
    (hQ : 0 < Q) (ho : ¬ (2:ℤ) ∣ P*Q)
    (hD : IsCoprime p (12*Q*(P*Q+z))) (huk : ¬ p ∣ 2*k)
    (hz : P*Q+z=3*(a+Q*k)) (hm : M=9*a^3+Q*m)
    (hb : 4*(3*M-z^3)=P*Q*((P*Q)^2+3*B))
    (hL : P*Q ≤ 3*(P*Q+z)) (hB : 2*B ≤ (P*Q)^2) (hk : 4*|k| ≤ P)
    (he : ShiftConic P Q z a k m c V) :
    ∃ x y : ℤ, x+y=P*Q ∧ x^3+y^3+z^3=3*M := by
  have hP0 : 0 < P := hP.symm ▸ pow_pos hp0 i
  have hL0 : 0 < P*Q+z := by linarith [mul_pos hP0 hQ]
  have hD0 : 0 < 12*Q*(P*Q+z) := by positivity
  unfold ShiftConic at he
  rw [←shift_conic_identity hQ hz hm hb] at he
  have hs := conic_size hP0 hD0 he (conic_band hP0 hQ hL hB hk) (by omega)
  have hv := conic_square hp hp0 hP hD huk he hs
  exact conic_decode (V:=V) ho (by rwa [hv])

#print axioms shift_conic_exact
end ThreeCubesResearch.CR
