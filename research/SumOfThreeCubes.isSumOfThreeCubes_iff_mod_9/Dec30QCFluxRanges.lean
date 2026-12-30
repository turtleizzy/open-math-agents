import Dec30QCFluxSqueeze

/-! Degree choices for the two denominator ranges. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

theorem Huge.low_err (s : Huge N k) (hq : k ≤ q)
    (hd : d ≤ h) (hh : h ≤ 600)
    (h₁ : k^h ≤ q*N^6000000) (h₂ : q*N^6000000 ≤ k^(h+1))
    (hr : r ≤ N^5100000*(6*(N^3/k)^(d+h)+N^5/q^3)) :
    k^d*q*r < k := by
  have hk := s.pos
  have hn : 0 < N := zero_lt_one.trans s.base
  have hq₀ := hk.trans_le hq
  apply squeeze s.big hk hq₀ hk hr
  · have h := pow_le_pow_right₀ s.base.le
      (show 5100000+3*(d+h)+1 ≤ 6000000 by omega)
    rw [mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left h hq₀.le).trans h₂) (by positivity))
    rw [← pow_add,← pow_succ',Nat.add_assoc]
  apply le_trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ s.one.le hd).trans h₁) (by positivity))
  rw [mul_assoc,← pow_add]
  have h := s.low (show 6000000+(5100000+6) ≤ 100000000 by decide)
  apply le_trans (mul_le_mul_of_nonneg_left h.le hq₀.le)
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ (s.one.le.trans hq) (by decide)) hk.le

theorem Huge.high_range (s : Huge N k) (hq : k^600 ≤ q) :
    ∃ b : ℕ, 10≤b ∧ k^(60*b)≤q ∧ q≤k^(66*b) := by
  have hb : 1 < k^60 := one_lt_pow₀ s.one (by decide)
  obtain ⟨b,h₁,h₂⟩ := exists_nat_pow_near ((one_le_pow₀ s.one.le).trans hq) hb
  rw [← pow_mul] at h₁ h₂
  have hl : 10≤b := by
    by_contra! h
    exact h₂.not_ge ((pow_le_pow_right₀ s.one.le (by omega : 60*(b+1)≤600)).trans hq)
  exact ⟨b,hl,h₁,h₂.le.trans (pow_le_pow_right₀ s.one.le (by omega))⟩

theorem Huge.low_range (s : Huge N k) (hq : k ≤ q) (hu : q < k^600) :
    ∃ h : ℕ, 0 < h ∧ h ≤ 600 ∧ k^h≤q*N^6000000 ∧ q*N^6000000≤k^(h+1) := by
  have hc := hq.trans (le_mul_of_one_le_right (s.pos.le.trans hq)
    (one_le_pow₀ (n:=6000000) s.base.le))
  obtain ⟨h,h₁,h₂⟩ := exists_nat_pow_near (s.one.le.trans hc) s.one
  have hl : 0 < h := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',zero_add,pow_one] at h₂
    exact h₂.not_ge hc
  have hh : h ≤ 600 := by
    by_contra! h'
    have h₃ := s.low (show 6000000 ≤ 100000000 by decide)
    have h₄ := mul_lt_mul_of_pos_left h₃ (s.pos.trans_le hq)
    apply h₄.not_ge
    apply le_trans _ h₁
    apply le_trans (mul_le_mul_of_nonneg_right hu.le s.pos.le)
    rw [← pow_succ]
    exact pow_le_pow_right₀ s.one.le (by omega)
  exact ⟨h,hl,hh,h₁,h₂.le⟩

#print axioms Huge.low_err
#print axioms Huge.high_range
#print axioms Huge.low_range


end
end Flux

end ThreeCubesResearch.QC
