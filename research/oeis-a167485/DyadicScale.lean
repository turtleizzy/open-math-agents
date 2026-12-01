import A167485.IntervalSeed
import A167485.PrimeWindows
import A167485.SmallGaps
import A167485.ScaleBounds
import A167485.Extend

namespace A167485

open Finset

theorem dyadic_scale (h n : ℕ) (hh : 128 ≤ h) (hlo : (2^h)^2 ≤ n) (hhi : n ≤ 4*(2^h)^2) :
    ∃ b T : ℕ, ∃ P : Finset ℕ,
      T < b^2 ∧ (∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p ≤ T) ∧ n ∈ P.subsetSum := by
  classical
  let X := 2^h
  let K := X/(1024*h^2)
  let J := 4*2^(h/2)
  let T := 2^(h+h/2)
  let m := X/(4*h)
  let P := (Ioc m X).filter Nat.Prime
  let Q := (Ioc X T).filter Nat.Prime
  have hpinfo (p : ℕ) (hp : p ∈ P) : m < p ∧ p ≤ X ∧ p.Prime := by
    simpa [P, and_assoc] using hp
  have pbound : ∀ p ∈ P, p ≤ X := fun p hp => (hpinfo p hp).2.1
  have hpc : X ≤ 4*h*P.card := prime_window_lower (by omega : 3 ≤ h)
  have hm : m ≤ P.card := calc
    _ ≤ (4*h*P.card)/(4*h) := Nat.div_le_div_right hpc
    _ = _ := Nat.mul_div_cancel_left _ (by omega)
  obtain ⟨d,hd,hu,B,hB,lower,upper,cross⟩ := small_gaps P X h pbound rfl hh hpc
  obtain ⟨hk,hdm,hcap,hJ,hT,hprimes,_⟩ := scale_bounds h d hh hd hu
  change 2*K+d+d*(X/d/K+1)*(2*J) ≤ m at hcap
  have hfac : 1 ≤ d*(X/d/K+1) := Nat.mul_pos hd (Nat.succ_pos _)
  have hJcap : 2*J ≤ d*(X/d/K+1)*(2*J) := Nat.le_mul_of_pos_left _ hfac
  have hbudget : K+J+d ≤ X := by have := Nat.div_le_self X (4*h); change m≤X at this; omega
  have hunit (p : ℕ) (hp : p ∈ P) : p.Coprime d := by
    apply (hpinfo p hp).2.2.coprime_iff_not_dvd.mpr
    intro hpd
    have := Nat.le_of_dvd hd hpd
    have := (hpinfo p hp).1
    omega
  obtain ⟨a,ha,hseed⟩ := interval_seed P B X d K J hd hk hJ pbound hunit hB lower upper cross
    (hcap.trans hm) hbudget
  have ht : 3 ≤ h+h/2 := by omega
  have htail : 4*X^2 ≤ ∑ p ∈ Q, p := prime_tail_lower ht hprimes
  have hXT : X ≤ T := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hmX : m ≤ X := Nat.div_le_self ..
  refine ⟨m+1,T,P∪Q,hT,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hpm,hpx,hpr⟩ := hpinfo p hp
      exact ⟨hpr,hpm,hpx.trans hXT⟩
    · obtain ⟨hp',hpr⟩ := mem_filter.mp hp
      obtain ⟨hxp,hpt⟩ := mem_Ioc.mp hp'
      exact ⟨hpr,hmX.trans_lt hxp,hpt⟩
  · apply extend_primes P X T a (2*X) (by change 2^1 ≤ 2^h; exact Nat.pow_le_pow_right (by decide) (by omega)) (le_refl _) pbound hseed
    · exact ha.trans hlo
    · change n ≤ a+2*X+ ∑ p ∈ Q, p
      exact (hhi.trans htail).trans (Nat.le_add_left ..)

end A167485
