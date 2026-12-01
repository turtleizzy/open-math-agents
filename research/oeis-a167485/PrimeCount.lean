import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

namespace A167485

open Finset

theorem pi_dyadic (h : ℕ) (hh : 3 ≤ h) :
    2^h ≤ 2 * h * Nat.primeCounting (2^h) := by
  obtain ⟨k,rfl⟩ : ∃ k, h = k+1 := ⟨h-1,by omega⟩
  let n : ℕ := 2^k
  have hn : 4 ≤ n := by
    change 2^2 ≤ 2^k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hX : 2*n = 2^(k+1) := by simp [n,pow_succ, Nat.mul_comm]
  have hlow : 2^n ≤ n.centralBinom := by
    have h := Nat.four_pow_lt_mul_centralBinom n hn
    have h4 : 4^n = (2^n)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    rw [h4] at h
    have hn2 : n ≤ 2^n := Nat.lt_two_pow_self.le
    by_contra! hbad
    nlinarith [Nat.mul_le_mul hn2 hbad.le]
  let S := (range (2*n+1)).filter Nat.Prime
  have hprod : (∏ p ∈ S, p ^ n.centralBinom.factorization p) = n.centralBinom := by
    apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_filter_of_ne
    intro p _ hp
    contrapose! hp
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp, pow_zero]
  have hupper : n.centralBinom ≤ (2*n)^S.card := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
  have hcard : S.card = Nat.primeCounting (2^(k+1)) := by
    simp [S, hX, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hcmp := hlow.trans hupper
  rw [hX, ← Nat.pow_mul, hcard] at hcmp
  have hexp : n ≤ (k+1)*Nat.primeCounting (2^(k+1)) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcmp
  rw [← hX]
  rw [← hX] at hexp
  nlinarith

end A167485
