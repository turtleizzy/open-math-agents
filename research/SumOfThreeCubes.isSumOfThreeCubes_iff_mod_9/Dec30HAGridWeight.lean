import Dec30HAGridCover

/-! Integer weights at the Boolean corners of the parameter cube. Neighbors lose at most the number of coordinates. -/
namespace ThreeCubesResearch.HA.Grid

open Finset
open scoped Classical
set_option maxHeartbeats 1100000
noncomputable section

variable {m n i j k a b N : ℕ}

variable {L : ℕ} {x y : Point} {s t : Finset ℕ}

def corners (m : ℕ) := (range m).powerset

def level (m : ℕ) (x : Point) (j : ℕ) := (range m).filter fun i => j < x i

theorem level_mem (m : ℕ) (x : Point) (j : ℕ) : level m x j ∈ corners m :=
  mem_powerset.mpr (filter_subset ..)

def sameLevels (m L : ℕ) (x y : Point) := (range L).filter fun j => level m x j = level m y j

def weight (m L : ℕ) (x y : Point) (s : Finset ℕ) :=
  ((sameLevels m L x y).filter fun j => level m x j = s).card

theorem weight_comm (m L : ℕ) (x y : Point) : weight m L x y = weight m L y x := by
  funext s
  unfold weight
  congr 1
  ext j
  simp only [mem_filter,sameLevels]
  grind

theorem weight_le (m L : ℕ) (x y : Point) (s : Finset ℕ) :
    weight m L x y s ≤ weight m L x x s := by
  apply card_le_card
  intro j u
  simp [sameLevels] at u ⊢
  tauto

theorem weight_sum (m L : ℕ) (x y : Point) :
    ∑ s ∈ corners m,weight m L x y s = (sameLevels m L x y).card := by
  unfold weight
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun j _ => level_mem m x j)]

theorem weight_self (m L : ℕ) (x : Point) :
    ∑ s ∈ corners m,weight m L x x s = L := by simp [weight_sum,sameLevels]

theorem Near.total {L : ℕ} (c : Near m x y) :
    L ≤ (∑ s ∈ corners m,weight m L x y s) + m := by
  let F := (range m).image fun i => min (x i) (y i)
  have e : range L ⊆ sameLevels m L x y ∪ F := by
    intro j u
    by_cases t : j ∈ F
    · exact mem_union_right _ t
    apply mem_union_left
    apply mem_filter.mpr
    refine ⟨u,?_⟩
    ext i
    simp only [level,mem_filter]
    by_cases k : i ∈ range m
    · have w := c i (mem_range.mp k)
      have v : min (x i) (y i) ≠ j := fun p => t (mem_image.mpr ⟨i,k,p⟩)
      grind
    simp [k]
  rw [weight_sum]
  have r := (card_le_card e).trans (card_union_le _ _)
  have d : F.card ≤ m := card_image_le.trans (card_range m).le
  rw [card_range] at r
  omega

theorem weight_opposite (u : i < m) (a : x i = 0) (b : y i = L) (s : Finset ℕ) :
    weight m L x x s = 0 ∨ weight m L y y s = 0 := by
  by_contra! z
  obtain ⟨j,t⟩ := card_pos.mp (Nat.pos_of_ne_zero z.1)
  obtain ⟨k,w⟩ := card_pos.mp (Nat.pos_of_ne_zero z.2)
  obtain ⟨_,g⟩ := mem_filter.mp t
  obtain ⟨f,h⟩ := mem_filter.mp w
  have r := mem_range.mp (mem_filter.mp f).1
  have l : i ∈ s := h ▸ (show i ∈ level m y k by simp [level,u,b,r])
  rw [←g] at l
  simp [level,a] at l

#print axioms Near.total
#print axioms weight_opposite

end
end ThreeCubesResearch.HA.Grid
