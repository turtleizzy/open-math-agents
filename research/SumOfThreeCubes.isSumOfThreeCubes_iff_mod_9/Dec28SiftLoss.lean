import Dec28SiftAvoid
import Mathlib.Data.Nat.Squarefree

/-! Every fixed power of the interval loss is bounded linearly in the integer being sifted. -/
namespace ThreeCubesResearch.IntervalSift

open Finset

theorem omega_bound {m : ℕ} (ne : m≠0) (d : ℕ) :
    (28^m.primeFactors.card)^d ≤ (28^d)^(28^d)*m := by
  let s := m.primeFactors
  let z : ℕ := 28^d
  let f := fun p : ℕ => p<z
  have a : (s.filter f).card≤z := by
    apply le_trans _ (card_range z).le
    exact card_le_card fun i h => mem_range.mpr (mem_filter.mp h).2
  have b : z^(s.filter (fun p => ¬ f p)).card≤m := by
    let t := s.filter (fun p => ¬ f p)
    have h : (∏ p ∈ t,p)∣m :=
      dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) m.prod_primeFactors_dvd
    apply le_trans _ (Nat.le_of_dvd (Nat.pos_of_ne_zero ne) h)
    rw [← prod_const]
    exact prod_le_prod (by intros;omega) fun i hi => le_of_not_gt (mem_filter.mp hi).2
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  change z^s.card≤z^z*m
  rw [← card_filter_add_card_filter_not (s:=s) f,pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by unfold z;positivity) a) b

#print axioms omega_bound

end ThreeCubesResearch.IntervalSift
