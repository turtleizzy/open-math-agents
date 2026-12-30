import Dec30RNProduct

/-! A signed estimate for short periods and an absolute estimate using all three coordinates. -/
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

def region (a : ℤ) (Y : ℕ) : Finset (Trip ℤ) :=
  block a Y ×ˢ (block a Y ×ˢ block a Y)

theorem region_card (a : ℤ) (Y : ℕ) : (region a Y).card = Y^3 := by
  simp [region,block_card]
  ring

include pair law in
theorem short_period (a : ℤ) (Y : ℕ) (hs : s.Nonempty) :
    ∑ v ∈ region a Y, weight s e v ≤
      (Y:ℝ)^2 * ↑(∏ i ∈ s, p i) * 24^s.card := by
  unfold region
  rw [sum_product]
  apply le_trans (b:=∑ _ ∈ block a Y, ∑ _ ∈ block a Y,
      (↑(∏ i ∈ s, p i):ℝ) * 24^s.card)
  · refine sum_le_sum fun x _ => ?_
    rw [sum_product]
    exact sum_le_sum fun y _ => cancel pair law (x:=x) (y:=y) a Y hs
  simp only [sum_const,block_card,nsmul_eq_mul]
  exact le_of_eq (by ring)

include pair in
theorem region_abs (a : ℤ) (s : Finset ι) (d : (∏ i ∈ s, p i) ≤ Y) :
    ∑ v ∈ region a Y, |weight s e v| ≤
      (2*(Y:ℝ)/(∏ i ∈ s, (p i:ℝ)))^3 * ∏ i ∈ s, ∑ w, |e i w| := by
  let R := 2*(Y:ℝ)/(∏ i ∈ s, (p i:ℝ))
  have rp : 0 ≤ R := by unfold R; positivity
  let f := fun i x y z => |e i (x,y,z)|
  let g := fun i x y => ∑ z, f i x y z
  let h := fun i x => ∑ y, g i x y
  have b (i x y) : 0 ≤ g i x y := sum_nonneg fun _ _ => abs_nonneg _
  have c (i x) : 0 ≤ h i x := sum_nonneg fun _ _ => b _ _ _
  have first (x : ℤ) : ∑ w ∈ block a Y ×ˢ block a Y, |weight s e (x,w)| ≤
      R*(R*∏ i ∈ s, h i x) := by
    rw [sum_product]
    refine le_trans (b:= ∑ y ∈ block a Y, R * ∏ i ∈ s, g i x y) ?_ ?_
    · apply sum_le_sum
      intro y _
      simp only [weight, abs_prod]
      exact bound_sum pair s a (fun i z => f i x y z) (fun _ _ => abs_nonneg _) d
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (bound_sum pair s a (fun i y => g i x y) (fun i y => b i x y) d) rp
  rw [region,sum_product]
  refine (sum_le_sum fun x _ => first x).trans ?_
  rw [←mul_sum,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound_sum pair s a h c d) rp) rp).trans
  have eq (i : ι) : ∑ x, h i x = ∑ w, |e i w| := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁:=ZMod (p i)) (α₂:=ZMod (p i))]
    rfl
  simp_rw [eq]
  unfold R
  exact le_of_eq (by ring)

#print axioms region_abs
#print axioms short_period

end
end ThreeCubesResearch.RN
