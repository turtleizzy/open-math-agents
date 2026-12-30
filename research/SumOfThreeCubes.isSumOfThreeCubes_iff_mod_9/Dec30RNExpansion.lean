import Dec30RNTerm

/-! Expansion around the local means for primes at most the square root of the box side. -/
namespace ThreeCubesResearch.RN

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


variable {ι : Type} {p : ι → ℕ} [∀ i, NeZero (p i)] {s : Finset ι}
variable {D Y : ℕ} {x y z : ℤ}


variable {e : ∀ i, Trip (ZMod (p i)) → ℝ}
variable (pair : Pairwise fun i j => Nat.Coprime (p i) (p j))
variable (law : ∀ i, Law (p i) (e i))

def density (s : Finset ι) (e : ∀ i, Trip (ZMod (p i)) → ℝ) (v : Trip ℤ) :=
  ∏ i ∈ s, (1 + e i (v.1,v.2.1,v.2.2))

include pair law in
theorem expansion (a : ℤ) (y : 0 < Y) (small : (48^s.card)^4 ≤ Y)
    (sub : ∀ i ∈ s, p i^2 ≤ Y) :
    ∑ v ∈ region a Y, density s e v ≤ 9*(Y:ℝ)^3 := by
  have part (t) (h : t ∈ s.powerset.erase ∅) :
      ((48:ℝ)^s.card) * ∑ v ∈ region a Y, weight t e v ≤
        (2*(Y:ℝ))^3 * 24^s.card := by
    obtain ⟨ne,sb⟩ := mem_erase.mp h
    have k := mem_powerset.mp sb
    have u := nonempty_term pair law a y small
      (fun _ h => sub _ (k h)) (nonempty_iff_ne_empty.mpr ne)
    push_cast at u
    exact u.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1:ℝ)≤24) (card_le_card k)) (by positivity))
  have main : ∑ t ∈ s.powerset.erase ∅, ∑ v ∈ region a Y, weight t e v ≤ (2*(Y:ℝ))^3 := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<48^s.card)
    rw [mul_sum]
    apply (sum_le_sum part).trans
    rw [sum_const,nsmul_eq_mul]
    have m : ((s.powerset.erase ∅).card:ℝ) ≤ (2:ℝ)^s.card := by
      exact_mod_cast ((card_le_card (erase_subset ∅ s.powerset)).trans_eq (card_powerset s))
    apply (mul_le_mul_of_nonneg_right m (by positivity)).trans
    rw [show (48:ℝ)=(2:ℝ)*24 by norm_num,mul_pow (2:ℝ) 24]
    exact le_of_eq (by ring)
  have z : ∅ ∈ s.powerset := mem_powerset.mpr (empty_subset s)
  simp only [density,prod_one_add]
  rw [sum_comm,← sum_erase_add _ _ z]
  simp only [prod_empty,sum_const,region_card,nsmul_eq_mul,mul_one,Nat.cast_pow]
  unfold weight at main
  linarith

#print axioms expansion

end
end ThreeCubesResearch.RN
