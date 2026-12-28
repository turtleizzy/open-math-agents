import Dec27CRConicRaw

/-! A fixed residue a modulo Q can be chosen divisible by p. Then k
is a unit at p for every sufficiently high first exponent. -/

namespace ThreeCubesResearch.CR

variable {p P Q M z k a m : ℤ} {i : ℕ}

theorem Raw.fixed (h : Raw M (P*Q) z) (hz : P*Q+z=3*(a+Q*k)) :
    ∃ m : ℤ, M=9*a^3+Q*m := by
  have h3 : IsCoprime Q 3 :=
    (h.unit.of_isCoprime_of_dvd_left (dvd_mul_left Q P)).of_isCoprime_of_dvd_right
      (by decide : (3:ℤ) ∣ 6)
  have hd : Q ∣ M-9*a^3 := by
    apply h3.dvd_of_dvd_mul_left
    obtain ⟨w,hw⟩ := h.dvd
    refine ⟨P*w+(3*k-P)*(z^2+3*z*a+9*a^2),?_⟩
    linear_combination hw+(z^2+3*z*a+9*a^2)*hz
  obtain ⟨t,ht⟩ := hd
  exact ⟨t,by linarith⟩

theorem Raw.shift_decode (h : Raw M (P*Q) z) (hp : Prime p) (hp0 : 0 < p)
    (hP : P=p^i) (hi : 0 < i) (hQ : 0 < Q) (hc : IsCoprime p Q)
    (hn : ¬ p ∣ 3*M) (hz : P*Q+z=3*(a+Q*k))
    (ha : p ∣ a) (ha' : 12*|a| ≤ P*Q) (hm : M=9*a^3+Q*m)
    {c V : ℤ} (he : ShiftConic P Q z a k m c V) :
    ∃ x y : ℤ, x+y=P*Q ∧ x^3+y^3+z^3=3*M := by
  have hu : p ∣ P*Q := dvd_mul_of_dvd_left (by rw [hP];exact dvd_pow_self p hi.ne') _
  have h6 := h.unit.of_isCoprime_of_dvd_left hu
  have h2 := h6.of_isCoprime_of_dvd_right (by decide : (2:ℤ) ∣ 6)
  have hL : ¬ p ∣ P*Q+z := by
    intro hd
    have hv : p ∣ z := (dvd_add_right hu).mp hd
    exact hn ((dvd_sub_left (dvd_pow hv (by decide : 3≠0))).mp (hu.trans h.dvd))
  have hD : IsCoprime p (12*Q*(P*Q+z)) := by
    rw [show (12:ℤ)=2*6 by decide]
    exact ((h2.mul_right h6).mul_right hc).mul_right (hp.coprime_iff_not_dvd.mpr hL)
  have huk : ¬ p ∣ 2*k := by
    intro hd
    apply hL
    rw [hz]
    exact dvd_mul_of_dvd_right (dvd_add ha (dvd_mul_of_dvd_right
      (h2.dvd_of_dvd_mul_left hd) Q)) _
  obtain ⟨B,hb,hB⟩ := h.bound
  exact shift_conic_exact hp hp0 hP hQ h.odd hD huk hz hm hb h.low hB
    (h.index hQ hz ha') he

#print axioms Raw.fixed
#print axioms Raw.shift_decode
end ThreeCubesResearch.CR
