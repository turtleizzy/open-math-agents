import Dec30LCPrice

/-! Conditioning on all prime choices outside a selected interval. -/
namespace ThreeCubesResearch.LC

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {α β γ : Type} {s d h k t m r a b j i K R L B : ℕ}
variable {I J A S D : Finset ℕ}

open Stride FX.Mesh DyadicCount

variable {q p w : ℕ} {n z : ℤ} {T : ℕ → Vec} {X Y Z : Vec}

def total (S : Finset ℕ) (b : ℕ) (f : ℕ → ℕ) :=
  ∑ I ∈ S.powerset, f (modAt b I)

theorem total_split (b : ℕ) (d : D ⊆ S) (f : ℕ → ℕ) :
    total S b f = ∑ A ∈ (S \ D).powerset, total D (modAt b A) f := by
  unfold total
  rw [←sum_product']
  symm
  apply sum_bij' (fun a _ => a.1 ∪ a.2) (fun I _ => (I \ D,I ∩ D))
  · intro a h
    obtain ⟨x,y⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset ((mem_powerset.mp x).trans sdiff_subset)
      ((mem_powerset.mp y).trans d))
  · intro I h
    apply mem_product.mpr
    refine ⟨mem_powerset.mpr ?_,mem_powerset.mpr inter_subset_right⟩
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_powerset.mp h a,b⟩
  · intro a h
    obtain ⟨x,y⟩ := mem_product.mp h
    have z := mem_powerset.mp y
    have t := mem_powerset.mp x
    apply Prod.ext
    · ext i
      have u : i ∈ a.1 → i ∉ D := fun h => (mem_sdiff.mp (t h)).2
      have v : i ∈ a.2 → i ∈ D := fun h => z h
      simp only [mem_sdiff,mem_union]
      tauto
    ext i
    have u : i ∈ a.1 → i ∉ D := fun h => (mem_sdiff.mp (t h)).2
    have v : i ∈ a.2 → i ∈ D := fun h => z h
    simp only [mem_inter,mem_union]
    tauto
  · exact fun I _ => sdiff_union_inter I D
  intro a h
  obtain ⟨x,y⟩ := mem_product.mp h
  have z : Disjoint a.1 a.2 :=
    disjoint_left.mpr fun _ u v => (mem_sdiff.mp (mem_powerset.mp x u)).2 (mem_powerset.mp y v)
  simp only [modAt,prod_union z,mul_assoc]

#print axioms total_split

end
end ThreeCubesResearch.LC
