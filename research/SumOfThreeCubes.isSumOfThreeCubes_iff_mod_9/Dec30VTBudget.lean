import Dec30VTAssign

/-! A uniform bound for the sum of polynomial degrees in terms of the product of support primes. -/
namespace ThreeCubesResearch.VT.Log

open Finset

set_option maxHeartbeats 2000000

variable {p k H : ℕ} {S : Finset ℕ}

theorem square (d : ℕ) : d^2≤3^d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|d
    · decide
    rcases d with _|d
    · decide
    rcases d with _|d
    · decide
    rw [pow_succ (3:ℕ) (d+2)]
    apply le_trans _ (Nat.mul_le_mul_right 3 (ih (d+2) (by omega)))
    rw [show (d+2)^2*3=(d+1+1+1)^2+(2*d^2+6*d+3) by ring]
    exact Nat.le_add_right _ _

def cut (k : ℕ) := 3^(3^(2*k+6))

def loss (k : ℕ) := cut k*(k*size (cut k))

theorem large (e : cut k≤p) : k*size p≤(k+1)*Nat.log 3 p := by
  have w : 3^(3^(2*k+6)) < 3^(digits p) :=
    lt_of_le_of_lt e (Nat.lt_pow_succ_log_self (by decide) _)
  have v : 3^(2*k+6)<digits p := lt_of_not_ge fun i =>
    w.not_ge (Nat.pow_le_pow_right (by decide) i)
  have u : 3^(2*k+6)<3^(Nat.log 3 (digits p)+1) :=
    v.trans (Nat.lt_pow_succ_log_self (by decide) _)
  have i : 2*k+6<Nat.log 3 (digits p)+1 := lt_of_not_ge fun l =>
    u.not_ge (Nat.pow_le_pow_right (by decide) l)
  have x := (square (Nat.log 3 (digits p))).trans
    (Nat.pow_log_le_self 3 (show digits p≠0 by unfold digits;omega))
  have y : k*(Nat.log 3 (digits p)+4)+1≤digits p := by nlinarith
  unfold size
  rw [show digits (digits p)=Nat.log 3 (digits p)+1 from rfl]
  have q : digits p=Nat.log 3 p+1 := rfl
  nlinarith only [y,congrArg (fun b => k*b) q,q]

theorem total_log (h : (∏ p∈S, p)≤H) (w : ∀ p∈S, 0<p) :
    (∑ p∈S, Nat.log 3 p)≤Nat.log 3 H := by
  have q : 3^(∑ p∈S, Nat.log 3 p)≤H := by
    apply le_trans _ h
    rw [←prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun p i => Nat.pow_log_le_self 3 (w p i).ne')
  have u := q.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1<3) H)
  exact Nat.le_of_lt_succ (lt_of_not_ge fun i => u.not_ge (Nat.pow_le_pow_right (by decide) i))

theorem budget (k : ℕ) (h : (∏ p∈S, p)≤H) (w : ∀ p∈S, 0<p) :
    k*(∑ p∈S, size p) ≤ (k+1)*Nat.log 3 H + loss k := by
  let V := S.filter (fun p => p<cut k)
  have v : V ⊆ range (cut k) := fun p l => mem_range.mpr (mem_filter.mp l).2
  have s : (∑ p∈V, k*size p) ≤ loss k := by
    calc
      _ ≤ ∑ _∈V, k*size (cut k) := sum_le_sum (fun p i =>
        Nat.mul_le_mul_left _ (increasing (mem_filter.mp i).2.le))
      _ = V.card*(k*size (cut k)) := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by simpa only [card_range] using card_le_card v)
  let W := S.filter (fun p => ¬p<cut k)
  have t : (∑ p∈W, k*size p) ≤ (k+1)*Nat.log 3 H := by
    calc
      _ ≤ ∑ p∈W, (k+1)*Nat.log 3 p := sum_le_sum (fun p i => large (not_lt.mp (mem_filter.mp i).2))
      _ = (k+1)*∑ p∈W, Nat.log 3 p := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ ((sum_le_sum_of_subset_of_nonneg
        (show W⊆S from filter_subset ..) (fun _ _ _ => Nat.zero_le _)).trans (total_log h w))
  rw [mul_sum,←sum_filter_add_sum_filter_not S (fun p => p<cut k),add_comm]
  exact Nat.add_le_add t s

#print axioms large
#print axioms budget

end ThreeCubesResearch.VT.Log
