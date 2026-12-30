import Dec30RNPart

/-! A saving for every nonempty term in the expansion. -/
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

variable {t : Finset ι} {R : ℕ}

include pair law in
theorem nonempty_term (a : ℤ) (y : 0 < Y) (r : R^4 ≤ Y)
    (sub : ∀ i ∈ t, p i^2 ≤ Y) (nt : t.Nonempty) :
    (R:ℝ) * ∑ w ∈ region a Y, weight t e w ≤ (2*(Y:ℝ))^3 * 24^t.card := by
  by_cases b : R^2 ≤ ∏ i ∈ t, p i
  · have k (i) (hi : i ∈ t) : p i * R^2 ≤ Y := by
      suffices sq : (p i * R^2)^2 ≤ Y^2 by
        by_contra! lt
        exact (Nat.pow_lt_pow_left lt (by decide : (2:ℕ) ≠ 0)).not_ge sq
      rw [mul_pow, ← pow_mul]
      exact (Nat.mul_le_mul (sub i hi) r).trans_eq (by ring)
    obtain ⟨v,h,l,m⟩ := medium t b y k
    exact part_sum pair law h a l m
  have d : R * (∏ i ∈ t,p i) ≤ Y := by
    apply le_trans _ r
    have hh : 0 < R := by by_contra! u; simp [Nat.eq_zero_of_le_zero u] at b
    apply (Nat.mul_le_mul_left R (le_of_lt (lt_of_not_ge b))).trans
    rw [show R * R^2=R^3 by ring]
    exact Nat.pow_le_pow_right hh (by decide)
  apply (mul_le_mul_of_nonneg_left (short_period pair law a Y nt) (Nat.cast_nonneg R)).trans
  have f : (R:ℝ) * ↑(∏ i ∈ t,p i) ≤ (Y:ℝ) := by exact_mod_cast d
  calc
    _ ≤ (Y:ℝ)^3 * 24^t.card := by
      linarith only [mul_le_mul_of_nonneg_left f
        (show (0:ℝ) ≤ (Y:ℝ)^2 * 24^t.card by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) Y]) _) (by positivity)

#print axioms nonempty_term

end
end ThreeCubesResearch.RN
