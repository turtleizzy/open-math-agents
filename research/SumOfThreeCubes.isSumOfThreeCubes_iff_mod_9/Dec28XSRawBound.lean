import Dec28XSActivation

/-! An explicit lower bound for the number of failed tests with ordinary
binary digits. The polynomial iteration for the square root has degree
108 in the failure count. -/
namespace ThreeCubesResearch.XS.Binary

open Finset

variable {n : ℤ} {J N : ℕ} {x y z : Short} {A W : Finset ℕ}

theorem transition_bound {r t : ℕ → ℕ} (grow : ∀ J, 2*J≤t J)
    (rate : ∀ J j, t J≤j → 2*J≤r j)
    (small : |n|<2^J) (hn : ¬ Represented n) (h : Precise n x y z N 0)
    (st : ∀ j≥J, j∉A → Step x j ∧ Step y j ∧ Step z j)
    (acc : ∀ j≤N, j∉W → Precise n x y z j (r j)) :
    N<repeatFrom (fun j => cost (2*W.card) (t j)) J (A.card+3) := by
  let g := fun j => cost (2*W.card) (t j)
  have inc (j : ℕ) : j≤g j := by
    have := grow j
    unfold g cost
    omega
  by_contra! length
  have le : J≤N := (repeat_ge inc J _).trans length
  obtain ⟨B,card,good⟩ := triple_activation small hn le h st
  have len : repeatFrom g J (B.card+1)≤N :=
    (repeat_mono inc J (by omega : B.card+1≤A.card+3)).trans length
  obtain ⟨L,jl,ln,hc⟩ := clean_interval inc (c:=AllClean x y z) B
    (fun j a _ => good j a) len
  have high := small.trans_le (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) jl)
  have lt := general_window (grow L) (rate L) high hn h
    (by unfold g cost; omega) ln hc acc
  exact lt_irrefl _ lt

def logBound (W J b : ℕ) := repeatFrom (fun j => cost W (2^(2*j))) J b

theorem log_growth (J j : ℕ) (h : 2^(2*J)≤j) : 2*J≤Nat.log 2 j :=
  (Nat.le_log_iff_pow_le (by decide) (lt_of_lt_of_le (by positivity : 0<(2:ℕ)^(2*J)) h).ne').mpr h

theorem raw_sqrt_bound (a b c : ℤ) (small : |n|<2^J) (hn : ¬ Represented n)
    (h : Precise n (raw a) (raw b) (raw c) N 0)
    (acc : ∀ j≤N, j∉W → Precise n (raw a) (raw b) (raw c) j (Nat.sqrt j)) :
    N<lengthBound (2*W.card) J 3 :=
  transition_bound (A:=∅) stretch_le stretch_growth small hn h
    (fun j _ _ => ⟨raw_step _ j,raw_step _ j,raw_step _ j⟩) acc

theorem raw_log_bound (a b c : ℤ) (small : |n|<2^J) (hn : ¬ Represented n)
    (h : Precise n (raw a) (raw b) (raw c) N 0)
    (acc : ∀ j≤N, j∉W → Precise n (raw a) (raw b) (raw c) j (Nat.log 2 j)) :
    N<logBound (2*W.card) J 3 :=
  transition_bound (A:=∅) (t:=fun j => 2^(2*j)) (fun _ => Nat.lt_two_pow_self.le)
    log_growth small hn h (fun j _ _ => ⟨raw_step _ j,raw_step _ j,raw_step _ j⟩) acc

#print axioms transition_bound
#print axioms raw_sqrt_bound
#print axioms raw_log_bound
end ThreeCubesResearch.XS.Binary
