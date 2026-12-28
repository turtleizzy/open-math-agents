import Dec28XSSparse

/-! The number of representations of an exponent as a sum of a fixed
number of terms is bounded independently of the exponent. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset

variable {S : Set ℕ} {C d t : ℕ} {l : List ℕ}

def insert (m : ℕ) (p : ℕ × List ℕ) : List ℕ :=
  p.2.take p.1 ++ m :: p.2.drop p.1

noncomputable def cover (S : Set ℕ) : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | d+1, t => (bin S (d+1) t).biUnion (fun m =>
    ((range (d+1)) ×ˢ cover S d (t-m)).image (insert m))

def cost (C : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => (2*C*(d+1)+1)*((d+1)*cost C d)

theorem Gap.cover_card (g : Gap S C) (d t : ℕ) :
    (cover S d t).card ≤ cost C d := by
  induction d generalizing t with
  | zero => simp [cover,cost]
  | succ d ih =>
    rw [cover,cost]
    refine (card_biUnion_le_card_mul _ _ ((d+1)*cost C d) ?_).trans
      (Nat.mul_le_mul_right _ (g.bin_card _ _))
    intro m _
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ (ih _)

theorem Over.cover_mem (o : Over S l) (len : l.length=d) (sum : l.sum=t) :
    l ∈ cover S d t := by
  induction d generalizing t l with
  | zero => simp [show l=[] by simpa using len,cover]
  | succ d ih =>
    obtain ⟨m,hm,mb⟩ := bin_max o len.le (by intro e; simp [e] at len)
    obtain ⟨a,b,_,e,h⟩ := List.exists_erase_eq hm
    rw [cover]
    apply mem_biUnion.mpr
    refine ⟨m,by rwa [←sum],mem_image.mpr ⟨(a.length,l.erase m),?_,?_⟩⟩
    · apply mem_product.mpr
      refine ⟨mem_range.mpr ?_,ih (o.remove m) ?_ ?_⟩
      · rw [e,List.length_append,List.length_cons] at len
        omega
      · rw [List.length_erase_of_mem hm]; omega
      · change (l.erase m).sum=t-m
        have := sum_split hm
        omega
    · rw [insert]
      simp only [h,List.take_left,List.drop_left]
      exact e.symm

theorem Gap.multiplicity (g : Gap S C) (A : Finset (List ℕ))
    (h : ∀ l ∈ A, Over S l ∧ l.length=d) (t : ℕ) :
    (A.filter (fun l => l.sum=t)).card ≤ cost C d := by
  refine (card_le_card ?_).trans (g.cover_card d t)
  intro l hl
  obtain ⟨a,b⟩ := mem_filter.mp hl
  exact (h l a).1.cover_mem (h l a).2 b

#print axioms Gap.multiplicity
end ThreeCubesResearch.XS.Sparse
