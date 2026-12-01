import Mathlib

namespace OMA.GoldbachMainTerm
open Finset ArithmeticFunction

lemma gcd_moebius_indicator (d n : ℕ) :
    ∑ e ∈ (d.gcd n).divisors, (moebius e : ℝ) = if Nat.Coprime d n then (1 : ℝ) else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f (d.gcd n)) (coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [coe_zeta_mul_apply, intCoe_apply, one_apply, Nat.coprime_iff_gcd_eq_one] using h

lemma sum_coprime_transpose {n : ℕ} (hn : 0<n) (S : Finset ℕ) (w : ℕ → ℝ) :
    ∑ d ∈ S.filter (fun d => Nat.Coprime d n), w d =
      ∑ e ∈ n.divisors, (moebius e : ℝ) * ∑ d ∈ S.filter (fun d => e ∣ d), w d := by
  have hset (d : ℕ) : n.divisors.filter (fun e => e ∣ d) = (d.gcd n).divisors := by
    ext e
    simp [Nat.mem_divisors, hn.ne', Nat.dvd_gcd_iff, and_comm]
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  calc
    _ = (if d.Coprime n then 1 else 0) * w d := by split <;> simp_all
    _ = _ := by
      rw [← gcd_moebius_indicator, ← hset, sum_mul, sum_filter]
end OMA.GoldbachMainTerm

namespace OMA.GoldbachMainTerm
lemma cutoff_controls_input {n : ℕ} (hn : 0 < n) :
    n^3 < (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1)^8 := by
  let q := Nat.sqrt (Nat.sqrt n)
  let D := Nat.sqrt (n/q)
  change n^3 < (D+1)^8
  have hq : 0<q := by dsimp [q]; exact Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hn)
  have hD : n/q < (D+1)^2 := Nat.lt_succ_sqrt' _
  have h : n < (D+1)^2*q := (Nat.div_lt_iff_lt_mul hq).mp hD
  have hq4 : q^4 ≤ n := by
    calc
      q^4 = (q^2)^2 := by ring
      _ ≤ (Nat.sqrt n)^2 := by gcongr; exact Nat.sqrt_le' _
      _ ≤ n := Nat.sqrt_le' _
  have hh : n^3*n < (D+1)^8*n := calc
    _ = n^4 := by ring
    _ < ((D+1)^2*q)^4 := by gcongr
    _ = (D+1)^8*q^4 := by ring
    _ ≤ _ := by gcongr
  exact Nat.lt_of_mul_lt_mul_right hh

lemma finite_cutoff_range {n : ℕ} (hn : 50000 < n) (hn' : n ≤ 1800000000000) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    58 ≤ D ∧ D ≤ 40000 := by
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 0<q := by dsimp [q]; exact Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hq4 : q^4 ≤ n := by
    calc
      q^4 = (q^2)^2 := by ring
      _ ≤ (Nat.sqrt n)^2 := by gcongr; exact Nat.sqrt_le' _
      _ ≤ n := Nat.sqrt_le' _
  have hq4' : n < (q+1)^4 := by
    calc
      n < (Nat.sqrt n+1)^2 := Nat.lt_succ_sqrt' _
      _ ≤ ((q+1)^2)^2 := by gcongr; exact Nat.lt_succ_sqrt' _
      _ = _ := by ring
  change 58 ≤ Nat.sqrt (n/q) ∧ Nat.sqrt (n/q) ≤ 40000
  constructor
  · rw [Nat.le_sqrt]
    apply (Nat.le_div_iff_mul_le hq).mpr
    by_cases h : 15 ≤ q
    · have h3 : 15^3 ≤ q^3 := by gcongr
      calc
        _ ≤ q^3*q := by gcongr; omega
        _ = q^4 := by ring
        _ ≤ _ := hq4
    · omega
  · apply Nat.lt_succ_iff.mp
    rw [Nat.sqrt_lt']
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    norm_num at ⊢
    by_cases h : 1125 ≤ q
    · omega
    · have hg : q^3 + 4*q^2 + 6*q + 4 ≤ 1124^3 + 4*1124^2 + 6*1124 + 4 := by gcongr <;> omega
      have heq : (q+1)^4=(q^3+4*q^2+6*q+4)*q+1 := by ring
      rw [heq] at hq4'
      calc
        n ≤ (q^3+4*q^2+6*q+4)*q := by omega
        _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hq
end OMA.GoldbachMainTerm
