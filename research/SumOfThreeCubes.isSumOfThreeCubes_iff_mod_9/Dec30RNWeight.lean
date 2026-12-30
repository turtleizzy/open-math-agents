import Dec30RNBox

/-! A large partial period saves its square root in the normalized absolute first moment. -/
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

variable {R : ℕ}

include law in
theorem avg (large : R^2 ≤ ∏ i ∈ s, p i) :
    (R:ℝ)*(∏ i ∈ s, ∑ w, |e i w|) ≤
      24^s.card * (∏ i ∈ s, (p i:ℝ))^3 := by
  have d : (R:ℝ)^2 ≤ ∏ i ∈ s, (p i:ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast large
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,←prod_pow]
  have e0 : 0 ≤ ∏ i ∈ s, (p i:ℝ) := by positivity
  apply (mul_le_mul d (prod_le_prod (fun i (_ : i ∈ s) =>
    sq_nonneg (∑ w, |e i w|)) (fun i _ => (law i).l1)) (by positivity) e0).trans
  rw [prod_mul_distrib,prod_const,prod_pow]
  calc
    _ = (24:ℝ)^s.card * ((∏ i ∈ s, (p i:ℝ))^3)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_self_pow₀
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 24)) (by decide : (2:ℕ)≠0)) (by positivity)

include pair law in
theorem large_sum (a : ℤ) (large : R^2 ≤ ∏ i ∈ s, p i)
    (low : (∏ i ∈ s, p i) ≤ Y) :
    (R:ℝ)*(∑ v ∈ region a Y, |weight s e v|) ≤ (2*(Y:ℝ))^3 * 24^s.card := by
  apply (mul_le_mul_of_nonneg_left (region_abs (e:=e) pair a s low) (Nat.cast_nonneg R)).trans
  have h : 0 < ∏ i ∈ s, (p i:ℝ) := by rw [← Nat.cast_prod];exact_mod_cast prod_pos' s
  rw [div_pow]
  apply le_trans _ (le_of_eq (show (2*(Y:ℝ))^3 / (∏ i ∈ s, (p i:ℝ))^3 *
      (24^s.card * (∏ i ∈ s, (p i:ℝ))^3) = (2*(Y:ℝ))^3 * 24^s.card by
        field_simp))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (avg law large) (by positivity)

#print axioms avg
#print axioms large_sum

end
end ThreeCubesResearch.RN
