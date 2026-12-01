import A167485.PrimeCount

namespace A167485

open Finset

private theorem prime_count_le_lower_add (u X : ℕ) :
    Nat.primeCounting X ≤ u + ((Ioc u X).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hin : X.primesLE ⊆ Icc 1 u ∪ (Ioc u X).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpX, hprime⟩ := Nat.mem_primesLE.mp hp
    by_cases hu : p ≤ u
    · exact mem_union_left _ (mem_Icc.mpr ⟨hprime.one_le, hu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpX⟩, hprime⟩)
  exact (card_le_card hin).trans (by simpa using card_union_le (Icc 1 u) ((Ioc u X).filter Nat.Prime))

theorem prime_window_lower {h : ℕ} (hh : 3 ≤ h) :
    let X := 2^h
    let P := (Ioc (X/(4*h)) X).filter Nat.Prime
    X ≤ 4*h*P.card := by
  let X := 2^h
  let u := X/(4*h)
  let P := (Ioc u X).filter Nat.Prime
  change X ≤ 4*h*P.card
  have hc := prime_count_le_lower_add u X
  change Nat.primeCounting X ≤ u + P.card at hc
  have hm := Nat.mul_le_mul_left (2*h) hc
  have hmu : 4*h*u ≤ X := Nat.mul_div_le X (4*h)
  have hpi := pi_dyadic h hh
  change X ≤ 2*h*Nat.primeCounting X at hpi
  nlinarith only [hpi,hm,hmu]

theorem prime_tail_lower {h t : ℕ} (ht : 3 ≤ t) (hy : 5*(2^h)*(2*t) ≤ 2^t) :
    4*(2^h)^2 ≤ ∑ p ∈ (Ioc (2^h) (2^t)).filter Nat.Prime, p := by
  let X := 2^h
  let Y := 2^t
  let R := (Ioc X Y).filter Nat.Prime
  have hhi : 5*X ≤ Nat.primeCounting Y := Nat.le_of_mul_le_mul_right
    (show 5*X*(2*t) ≤ Nat.primeCounting Y*(2*t) by
      simpa [Y,Nat.mul_comm (2*t)] using hy.trans (pi_dyadic t ht)) (by omega)
  have hcard := prime_count_le_lower_add X Y
  change Nat.primeCounting Y ≤ X + R.card at hcard
  have hr : 4*X ≤ R.card := by omega
  calc
    4*X^2 = 4*X*X := by ring
    _ ≤ R.card*X := Nat.mul_le_mul_right X hr
    _ = ∑ _p ∈ R, X := by simp
    _ ≤ _ := sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le

end A167485
