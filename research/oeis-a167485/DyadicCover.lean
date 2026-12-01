import Mathlib.Data.Nat.Log
import Mathlib.Tactic

namespace A167485

/-- The intervals from the large-scale construction cover every unshifted
subset-sum target from the first left endpoint onwards. -/
theorem dyadic_cover {R : ℕ → Prop}
    (high : ∀ h : ℕ, 128 ≤ h → ∀ s : ℕ, (2^h)^2 ≤ s → s ≤ 4*(2^h)^2 → R s)
    {s : ℕ} (hs : 2^256 ≤ s) : R s := by
  let h := Nat.log 4 s
  have hh : 128 ≤ h := Nat.le_log_of_pow_le (by decide) (show 4^128 ≤ s by exact hs)
  have hpow : (4:ℕ)^h = (2^h)^2 := by
    calc
      (4:ℕ)^h = (2^2)^h := by norm_num
      _ = 2^(2*h) := (pow_mul ..).symm
      _ = 2^(h*2) := by rw [Nat.mul_comm]
      _ = (2^h)^2 := pow_mul ..
  apply high h hh s
  · rw [← hpow]
    exact Nat.pow_log_le_self 4 ((by positivity : 0 < (2:ℕ)^256).trans_le hs).ne'
  · rw [← hpow, Nat.mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 4) s).le

end A167485
