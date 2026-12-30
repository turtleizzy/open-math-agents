import Dec30RNTile

/-! A product of incidence deviations has cancellation over one period. -/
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

def weight (s : Finset ι) (e : ∀ i, Trip (ZMod (p i)) → ℝ) (v : Trip ℤ) :=
  ∏ i ∈ s, e i (v.1,v.2.1,v.2.2)

theorem prod_pos' (s : Finset ι) : 0 < ∏ i ∈ s, p i :=
  prod_pos fun _ _ => NeZero.pos _

include pair in
theorem bound_sum (s : Finset ι) (a : ℤ)
    (f : ∀ i, ZMod (p i) → ℝ) (h : ∀ i y, 0 ≤ f i y)
    (d : (∏ i ∈ s, p i) ≤ Y) :
    ∑ x ∈ block a Y, ∏ i ∈ s, f i x ≤
      (2*(Y:ℝ)/(∏ i ∈ s, (p i:ℝ))) * ∏ i ∈ s, ∑ y, f i y := by
  have k := fill (prod_pos' (p:=p) s) (fun t => block_crt pair s t f)
    (fun _ => prod_nonneg fun i _ => h i _) a Y
  rw [div_mul_eq_mul_div, le_div_iff₀' (prod_pos fun i _ => by exact_mod_cast NeZero.pos (p i)),
      ← Nat.cast_prod]
  exact k.trans (mul_le_mul_of_nonneg_right
    (by rw [two_mul]; exact add_le_add le_rfl (Nat.cast_le.mpr d))
      (prod_nonneg fun i _ => sum_nonneg fun y _ => h i y))

include pair law in
theorem cancel (a : ℤ) (Y : ℕ) (hs : s.Nonempty) :
    ∑ z ∈ block a Y, weight s e (x,y,z) ≤ (↑(∏ i ∈ s, p i):ℝ) * 24^s.card := by
  apply remainder (prod_pos' (p:=p) s) _ (by positivity)
  · intro z
    refine (le_abs_self _).trans ?_
    rw [weight,Finset.abs_prod]
    exact (prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => (law i).abs _)).trans_eq
      (by rw [prod_const])
  intro t
  rw [show (∑ z ∈ block t (∏ i ∈ s, p i), weight s e (x,y,z)) =
      ∏ i ∈ s, ∑ z : ZMod (p i), e i (x,y,z) from
    block_crt pair s t (fun i z => e i (x,y,z))]
  obtain ⟨i,hi⟩ := hs
  exact prod_eq_zero hi ((law i).zero _ _)

#print axioms bound_sum
#print axioms cancel

end
end ThreeCubesResearch.RN
