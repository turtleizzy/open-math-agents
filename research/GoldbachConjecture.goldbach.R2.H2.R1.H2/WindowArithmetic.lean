import WindowRows
import PackedPrimes

/-!
# Checking the endpoint row caps for even inputs from 50002 through 51000

The arithmetic certificates compare the packed digits against both real-error
enclosures and verify the integer budget for every input. The only input to the
range theorem is the identification of the 72 endpoint rows with prime sums.
-/

namespace GoldbachFinite
open Finset

abbrev EndpointRowIdentity : Prop :=
  ∀ P ∈ windowEnds, ∀ d ∈ windowModuli, ∀ a < d,
    histSum P d a = (rowCode P d % radix^(a+1))/radix^a

private def digit (P d a : ℕ) := (rowCode P d % radix^(a+1)) / radix^a

def rowCheck (L U d a : ℕ) : Bool := decide (
  U*scale + d.totient*logHi U ≤
    d.totient*(6931*(digit (L-2) d a / packBase) + windowCaps L d a) ∧
  d.totient*(6932*(digit (U-2) d a / packBase + digit (U-2) d a % packBase)) ≤
    L*scale + d.totient*windowCaps L d a)

private def budget (L n : ℕ) : ℕ :=
  ∑ d ∈ windowModuli, if d.Coprime n then logHi d*windowCaps L d (n%d) else 0

private theorem active_window_mem {n d : ℕ} (hn : 50002 ≤ n) (hN : n ≤ 51000)
    (he : Even n) (hd : d ∈ active n) : d ∈ windowModuli := by
  obtain ⟨hi, hc, hd2, hsq⟩ := mem_filter.mp hd
  have hden : 14 ≤ n.sqrt.sqrt :=
    (show 14 ≤ (50002:ℕ).sqrt.sqrt by decide +kernel).trans (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hn))
  have hcut : Nat.sqrt (n/n.sqrt.sqrt) ≤ 60 :=
    (Nat.sqrt_le_sqrt (Nat.div_le_div hN hden (by decide +kernel))).trans (by decide +kernel)
  have hle := (mem_Icc.mp hi).2.trans hcut
  have hodd : Odd d := Nat.coprime_two_right.1 (hc.of_dvd_right he.two_dvd)
  have hmem : ∀ k : Fin 61, 2 ≤ k.val → Odd k.val → Squarefree k.val → k.val ∈ windowModuli := by
    decide +kernel
  exact hmem ⟨d, by omega⟩ hd2 hodd hsq

private theorem active_budget_le {L n : ℕ} (hn : 50002 ≤ n) (hN : n ≤ 51000) (he : Even n) :
    (∑ d ∈ active n, logHi d*windowCaps L d (n%d)) ≤ budget L n := by
  let f := fun d : ℕ => if d.Coprime n then logHi d*windowCaps L d (n%d) else 0
  calc
    _ = ∑ d ∈ active n, f d := by
      apply sum_congr rfl
      intro d hd
      simp [f,(mem_filter.mp hd).2.1]
    _ ≤ _ := sum_le_sum_of_subset (fun _ hd => active_window_mem hn hN he hd)

def onRange (f : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => onRange f base k && f (base+k)

theorem onRange_of_mem {f : ℕ → Bool} {base len x : ℕ}
    (h : onRange f base len) (hlo : base ≤ x) (hhi : x < base+len) : f x := by
  induction len with
  | zero => omega
  | succ k ih =>
    have ⟨hp,hl⟩ : onRange f base k = true ∧ f (base+k) = true := by simpa [onRange] using h
    by_cases hx : x = base+k
    · simpa [hx] using hl
    · exact ih hp (by omega)

def budgetCheck (L i : ℕ) := decide (5*budget L (L+2*i) ≤ (L+2*i)*scale^2)

theorem checked_window {L U n : ℕ} (hL0 : 50002 ≤ L) (hU0 : U ≤ 51000)
    (hL : L ≤ n) (hU : n ≤ U) (he : Even n) (hLE : L-2 ∈ windowEnds)
    (hUE : U-2 ∈ windowEnds) (hrows : EndpointRowIdentity)
    (hcaps : ∀ d ∈ windowModuli, ∀ a < d, rowCheck L U d a)
    (hbudget : 5*budget L n ≤ n*scale^2) :
    filteredWeight n ≤ (1/5:ℝ)*n := by
  apply finite_window_certify (by omega) he hL hU (by omega) (windowCaps L)
  · intro d hd
    have hdm := active_window_mem (hL0.trans hL) (hU.trans hU0) he hd
    have hd2 := (mem_filter.mp hd).2.2.1
    have ha := Nat.mod_lt n (show 0<d by omega)
    simpa only [digit,hrows _ hLE _ hdm _ ha, hrows _ hUE _ hdm _ ha]
      using of_decide_eq_true (hcaps d hdm _ ha)
  · exact (Nat.mul_le_mul_left _ (active_budget_le (hL0.trans hL) (hU.trans hU0) he)).trans hbudget

end GoldbachFinite
