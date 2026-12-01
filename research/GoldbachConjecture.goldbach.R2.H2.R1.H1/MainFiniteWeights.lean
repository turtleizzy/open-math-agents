import FiniteLog
import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1

/-! One-sided integer coefficients for the catalogue's exact signed short-divisor
main term. A positive coefficient is rounded down, and a negative coefficient
is rounded away from zero. -/
namespace OMA.GoldbachMainTerm
open Finset GoldbachFinite

def gain (d : ℕ) : ℕ :=
  if ArithmeticFunction.moebius d = -1 then logLo d / d.totient else 0

def debit (d : ℕ) : ℕ :=
  if d ≠ 1 ∧ ArithmeticFunction.moebius d = 1 then logHi d / d.totient + 1 else 0

def laneScore (n D : ℕ) : ℕ :=
  ∑ d ∈ Icc 1 D, if d.Coprime n then gain d else debit d

def debitSum (D : ℕ) : ℕ := ∑ d ∈ Icc 1 D, debit d

def mainCut (n : ℕ) := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))

lemma mainCut_constant {j L U q D : ℕ} (hl : L ≤ j) (hu : j ≤ U)
    (hqL : Nat.sqrt (Nat.sqrt (2*L)) = q) (hqU : Nat.sqrt (Nat.sqrt (2*U)) = q)
    (hDL : Nat.sqrt (2*L/q) = D) (hDU : Nat.sqrt (2*U/q) = D) :
    mainCut (2*j) = D := by
  have hL := Nat.mul_le_mul_left 2 hl
  have hU := Nat.mul_le_mul_left 2 hu
  have hq := le_antisymm (hqU ▸ Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hU))
    (hqL ▸ Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hL))
  rw [mainCut,hq]
  exact le_antisymm (hDU ▸ Nat.sqrt_le_sqrt (Nat.div_le_div_right hU))
    (hDL ▸ Nat.sqrt_le_sqrt (Nat.div_le_div_right hL))

lemma signed_weight_lower {d : ℕ} (hd : 0 < d) :
    (gain d : ℝ) - debit d ≤ scale * (-(ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  have hphi : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have h := log_bounds hd
  rcases ArithmeticFunction.moebius_eq_or d with hμ | hμ | hμ
  · simp [gain,debit,hμ]
  · by_cases hd1 : d=1
    · subst d; simp [gain,debit,hμ]
    have hpos : gain d = 0 := by simp [gain,hμ]
    have hneg : debit d = logHi d / d.totient + 1 := by simp [debit,hμ,hd1]
    rw [hpos,hneg,hμ]
    push_cast
    have ht : (logHi d : ℝ) ≤ ((logHi d / d.totient : ℕ)+1:ℝ)*d.totient := by
      exact_mod_cast (by simpa [mul_comm] using
        (Nat.lt_mul_div_succ (logHi d) (Nat.totient_pos.mpr hd)).le :
          logHi d ≤ (logHi d/d.totient + 1)*d.totient)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hphi).mpr
    nlinarith [h.2]
  · simp only [gain,debit,hμ,if_true,Int.reduceNeg,Int.reduceEq,and_false,if_false,
      Nat.cast_zero,sub_zero,Int.cast_neg,Int.cast_one,neg_neg,one_mul]
    have ht : ((logLo d / d.totient : ℕ) : ℝ)*d.totient ≤ logLo d := by
      exact_mod_cast Nat.div_mul_le_self (logLo d) d.totient
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hphi).mpr (ht.trans h.1)

/-- Any strictly positive fixed-point margin proves the original main-term
inequality for this input and cutoff. -/
theorem main_term_from_score {n D : ℕ} (h : scale + debitSum D < laneScore n D) :
    (1 : ℝ) < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient) := by
  have hh : (scale : ℝ) < (laneScore n D : ℝ) - debitSum D := by exact_mod_cast (by omega :
    (scale : ℤ) < (laneScore n D : ℤ) - debitSum D)
  have hsum : (laneScore n D : ℝ) - debitSum D ≤ scale * (-(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient)) := by
    unfold laneScore debitSum
    push_cast
    rw [← sum_sub_distrib, ← sum_neg_distrib, mul_sum, sum_filter]
    apply sum_le_sum
    intro d hd
    split_ifs with hc
    · simpa [hc,neg_div,neg_mul] using signed_weight_lower (mem_Icc.mp hd).1
    · simp
  have hp : (0:ℝ)<scale := by norm_num [scale]
  apply (lt_of_mul_lt_mul_left ?_ hp.le)
  simpa only [mul_one] using hh.trans_le hsum

#print axioms main_term_from_score
end OMA.GoldbachMainTerm
