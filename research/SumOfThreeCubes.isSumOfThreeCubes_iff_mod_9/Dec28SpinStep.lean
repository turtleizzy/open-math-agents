import Dec28SpinClean

/-! Lifting the marked congruence and the level together at a prime divisor of the determinant. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {q k a z n : ℤ} {i : ℕ}

private theorem lift_pair (h : source a a z ≡ n [ZMOD q^i])
    (ha : IsCoprime q (6*a^2)) (hi : 0 < i) :
    ∃ b : ℤ, b ≡ a [ZMOD q^i] ∧ source b b z ≡ n [ZMOD q^(i+1)] := by
  obtain ⟨r,hr⟩ := h.dvd
  obtain ⟨c,d,e⟩ := ha
  let t := q^i*(d*r)
  have ht : q^(i+1) ∣ t^2 := by
    unfold t
    rw [mul_pow,←pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have ho : n - source a a z - 6*a^2*t = q^(i+1)*(c*r) := by
    unfold t
    rw [pow_succ]
    linear_combination hr - q^i*r*e
  refine ⟨a+t,Int.modEq_iff_dvd.mpr ⟨-(d*r),by unfold t; ring⟩,
    Int.modEq_iff_dvd.mpr ?_⟩
  rw [show n-source (a+t) (a+t) z = (n-source a a z-6*a^2*t)-t^2*(6*a+2*t) by
    unfold source; ring,ho]
  exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_left ht _)

theorem Row.step (h : Row n (q^i) k a a z)
    (hq : IsCoprime q 6) (hk : q ∣ k) (hi : 0 < i) :
    ∃ b w : ℤ, Row n (q^(i+1)) k b b w := by
  let w := k*denominator a a z
  have hw : w ≡ z [ZMOD q^i] := by simpa [w] using h.mark.symm
  have u := h.unit.of_isCoprime_of_dvd_left (dvd_pow_self _ hi.ne')
  have ua : IsCoprime q (6*a^2) := hq.mul_right
    (u.of_isCoprime_of_dvd_right ⟨(a+z)^2,by unfold denominator energy; ring⟩)
  have es := (source_congr (Int.ModEq.refl a) (Int.ModEq.refl a) hw).trans h.level
  obtain ⟨b,hb,he⟩ := lift_pair es ua hi
  have ec := den_congr hb hb hw
  refine ⟨b,w,he,?_,?_⟩
  · exact (coprime_transfer (ec.of_dvd (dvd_pow_self _ hi.ne')) u).pow_left
  · rw [sub_self,zero_add,pow_succ']
    change k*denominator a a z ≡ _ [ZMOD _]
    obtain ⟨t,ht⟩ := hk
    rw [ht,mul_assoc,mul_assoc q]
    exact (ec.symm.mul_left t).mul_left'

theorem Row.powers (h : Row n q k a a z) (hq : IsCoprime q 6) (hk : q ∣ k) (j : ℕ) :
    ∃ b w : ℤ, Row n (q^(j+1)) k b b w := by
  induction j with
  | zero => exact ⟨a,z,by simpa using h⟩
  | succ j ih =>
    obtain ⟨b,w,t⟩ := ih
    exact t.step hq hk (by omega)

end ThreeCubesResearch.Spin
