import Dec30NXCommonPeriod

/-! The number of distinct row norms is bounded by the product of column widths. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {ι : Type*} [Fintype ι]

def width {α : Type*} [DecidableEq α] (v : ι → α) : ℕ := (Finset.univ.image v).card
def volume (d : ℕ → ℕ) (r : ℕ) : ℕ := ∏ j ∈ Finset.range r, d j
def partialProduct (X : ι → ℕ → Eis) (e : ℕ → ℕ) (r : ℕ) (i : ι) : Eis :=
  ∏ j ∈ Finset.range r, (X i j)^(e j)

theorem width_comp {α β : Type*} [DecidableEq α] [DecidableEq β] (f : ι → α) (g : α → β) :
    width (fun i => g (f i)) ≤ width f := by
  unfold width
  rw [←Function.comp_def,←Finset.image_image]
  exact Finset.card_image_le

theorem width_mul (a b : ι → ℤ) : width (fun i => a i*b i)≤width a*width b := by
  let A := Finset.univ.image a
  let B := Finset.univ.image b
  have t : (Finset.univ.image fun i => a i*b i) ⊆ Finset.image₂ (· * ·) A B := by
    intro x h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image₂.mpr ⟨a i,Finset.mem_image_of_mem _ (Finset.mem_univ i),
      b i,Finset.mem_image_of_mem _ (Finset.mem_univ i),rfl⟩
  exact (Finset.card_le_card t).trans (Finset.card_image₂_le _ _ _)

theorem width_partialProduct {d : ℕ → ℕ} {X : ι → ℕ → Eis}
    (a : ∀ j, width (fun i => (X i j).norm)≤d j) (e : ℕ → ℕ) (r : ℕ) :
    width (fun i => (partialProduct X e r i).norm)≤volume d r := by
  induction r with
  | zero =>
    simp only [partialProduct,volume,Finset.range_zero,Finset.prod_empty,map_one,width]
    apply le_trans _ (Finset.card_singleton (1:ℤ)).le
    apply Finset.card_le_card
    intro t h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_singleton_self _
  | succ r h =>
    have v : volume d (r+1)=volume d r*d r := Finset.prod_range_succ _ _
    rw [v]
    simp only [partialProduct,Finset.prod_range_succ,map_mul,map_pow]
    exact (width_mul _ _).trans (Nat.mul_le_mul h
      ((width_comp (fun i => (X i r).norm) (fun x => x^(e r))).trans (a _)))

theorem card_shifts (U : ι → Eis) (p : ℕ) :
    (shifts U p).card≤ width (fun i => (U i).norm)+1 :=
  (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (width_comp (fun i => (U i).norm) (fun x => (x:ZMod p))) 1)

#print axioms width_partialProduct
#print axioms card_shifts

end Common

end ThreeCubesResearch.NX
