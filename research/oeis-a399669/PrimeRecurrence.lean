import PreviousPartitions
import Mathlib

namespace A399669
open Finset

/-- Odd primes strictly after the initial odd prime 3. -/
def returnPrimes (t : ℕ) := (Nat.primesLE t).filter fun q => 3<q

def lastOddPrime (t : ℕ) := max 3 ((returnPrimes t).sup id)

def primeSpan (t : ℕ) := lastOddPrime t-3

/-- Distance, in integer values, to the previous odd prime. It is used at primes after 3. -/
def priorGap (q : ℕ) := q-lastOddPrime (q-1)

lemma mem_return {q t : ℕ} : q∈returnPrimes t ↔ q≤t ∧ q.Prime ∧ 3<q := by
  simp only [returnPrimes,mem_filter,Nat.mem_primesLE]
  tauto

private lemma returns_succ (t : ℕ) : returnPrimes (t+1) =
    if (t+1).Prime ∧ 3<t+1 then insert (t+1) (returnPrimes t) else returnPrimes t := by
  ext q
  by_cases h : (t+1).Prime ∧ 3<t+1
  · simp only [if_pos h,mem_insert,mem_return]
    by_cases he : q=t+1
    · subst q;simp [h]
    · grind
  · simp only [if_neg h,mem_return]
    by_cases he : q=t+1
    · subst q;tauto
    · grind

theorem lastOddPrime_bound (t : ℕ) : lastOddPrime t ≤ max 3 t := by
  apply max_le (le_max_left ..)
  apply Finset.sup_le
  intro q hq
  exact (mem_return.1 hq).1.trans (le_max_right ..)

private lemma last_succ (t : ℕ) : lastOddPrime (t+1) =
    if (t+1).Prime ∧ 3<t+1 then t+1 else lastOddPrime t := by
  unfold lastOddPrime
  rw [returns_succ]
  split
  · rename_i h
    rw [Finset.sup_insert,id_eq]
    change max 3 (max (t+1) ((returnPrimes t).sup id))=t+1
    have hs := le_trans (le_max_right 3 ((returnPrimes t).sup id)) (lastOddPrime_bound t)
    omega
  · rfl

theorem lastOddPrime_prime (t : ℕ) : (lastOddPrime t).Prime := by
  induction t with
  | zero => decide
  | succ t ih => rw [last_succ];split <;> tauto

theorem le_lastOddPrime {p t : ℕ} (pp : p.Prime) (hle : p≤t) : p≤lastOddPrime t := by
  by_cases h : 3<p
  · exact (Finset.le_sup (f:=id) (mem_return.2 ⟨hle,pp,h⟩)).trans (le_max_right ..)
  · exact (show p≤3 by omega).trans (le_max_left ..)

theorem primeSpan_le (t : ℕ) : primeSpan t ≤ t := by
  have := lastOddPrime_bound t
  unfold primeSpan
  omega

theorem primeSpan_ge_of_prime {p t : ℕ} (hp : p.Prime) (_h3 : 3≤p) (hpt : p≤t) : p-3 ≤ primeSpan t :=
  Nat.sub_le_sub_right (le_lastOddPrime hp hpt) 3

lemma priorGap_even {q : ℕ} (hq : q.Prime) (h3 : 3<q) :
    2*(priorGap q/2)=priorGap q := by
  have hprev := lastOddPrime_prime (q-1)
  have hlast : 3≤lastOddPrime (q-1) := le_max_left ..
  obtain ⟨i,hi⟩ := hq.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hprev.odd_of_ne_two (by omega)
  unfold priorGap
  omega

/-- The previous Goldbach partition containing the same summand is exactly
half the partner prime's preceding odd-prime gap away. -/
theorem gap_survival_iff (q H : ℕ) (pp : q.Prime) (h3 : 3<q) :
    (∀ j∈Finset.Icc 1 H, ¬(q-2*j).Prime) ↔ H<priorGap q/2 := by
  let r := lastOddPrime (q-1)
  have hr := lastOddPrime_prime (q-1)
  have hrs : r<q := by have := lastOddPrime_bound (q-1);dsimp [r];omega
  have he := priorGap_even pp h3
  have gap : priorGap q=q-r := rfl
  constructor
  · intro h
    by_contra! hn
    have hpos : 1≤priorGap q/2 := by omega
    have hqr : q-2*(priorGap q/2)=r := by omega
    exact h _ (mem_Icc.2 ⟨hpos,hn⟩) (hqr ▸ hr)
  · intro h j hj hs
    obtain ⟨hj1,hjH⟩ := mem_Icc.1 hj
    have hless : q-2*j≤q-1 := by omega
    have hle : q-2*j≤r := le_lastOddPrime hs hless
    omega

/-- The successive prime gaps telescope exactly, with 3 as the starting prime. -/
theorem sum_priorGap (t : ℕ) : ∑ q∈returnPrimes t,priorGap q=primeSpan t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [returns_succ]
    unfold primeSpan at ih ⊢
    rw [last_succ]
    split
    · rename_i h
      have hn : t+1∉returnPrimes t := fun ht => by have := (mem_return.1 ht).1;omega
      rw [sum_insert hn,ih,priorGap,Nat.add_one_sub_one]
      have hlast := lastOddPrime_bound t
      have hlo : 3≤lastOddPrime t := le_max_left ..
      omega
    · exact ih

end A399669
#print axioms A399669.gap_survival_iff
#print axioms A399669.sum_priorGap
