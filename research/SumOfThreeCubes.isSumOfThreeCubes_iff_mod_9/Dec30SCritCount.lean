import Dec30SCritBits

/-! Finite double counting on Boolean cubes. All estimates in this module
are over the natural numbers. No asymptotic or analytic input is used. -/
namespace ThreeCubesResearch.SCrit
open Finset

abbrev Bits := Finset ℕ
abbrev Region := Finset Bits

namespace Count

variable {S : Bits} {X Y : Region} {k l R : ℕ} {F : Bits → Bits}

/-- Count outgoing k-subsets together with their recoverable images.
The list of permitted reverse subsets is allowed to vary with the image. -/
theorem transport (X Y : Region) (l k : ℕ) (out : Bits → Bits) (arrive : Bits → Region)
    (move back : Bits → Bits → Bits) (low : ∀ x ∈ X, l ≤ #(out x))
    (step : ∀ x ∈ X, ∀ t ⊆ out x, #t=k →
       move x t ∈ Y ∧ t ∈ arrive (move x t) ∧ back (move x t) t=x) :
    #X * l.choose k ≤ ∑ y ∈ Y, #(arrive y) := by
  let A : Region → (Bits → Region) → Finset (Σ _ : Bits, Bits) :=
    fun Z W => Z.sigma W
  let O := fun x => powersetCard k (out x)
  let f : (Σ _ : Bits, Bits) → (Σ _ : Bits, Bits) := fun p => ⟨move p.1 p.2,p.2⟩
  let g : (Σ _ : Bits, Bits) → (Σ _ : Bits, Bits) := fun p => ⟨back p.1 p.2,p.2⟩
  have t (p : Σ _ : Bits, Bits) (h : p ∈ A X O) : f p ∈ A Y arrive ∧ g (f p) = p := by
    obtain ⟨x,r⟩ := p
    obtain ⟨hx,hr⟩ := mem_sigma.mp h
    obtain ⟨s,c⟩ := mem_powersetCard.mp hr
    obtain ⟨a,b,w⟩ := step x hx r s c
    exact ⟨mem_sigma.mpr ⟨a,b⟩,by simp [g,f,w]⟩
  have b : #(A X O) ≤ #(A Y arrive) := by
    apply card_le_card_of_injOn f (fun p hp => (t p hp).1)
    intro p hp q hq e
    rw [← (t p hp).2,← (t q hq).2,e]
  simp only [A,card_sigma,O,card_powersetCard] at b
  apply le_trans _ b
  rw [← Nat.nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => Nat.choose_le_choose k (low x hx)

theorem remove (low : ∀ x ∈ X, l ≤ #(F x)) (size : ∀ x ∈ X, F x ⊆ x)
    (vertices : ∀ x ∈ X, x ⊆ S)
    (step : ∀ x ∈ X, ∀ t ⊆ F x, #t=k → x \ t ∈ Y) :
    #X * l.choose k ≤ #Y * (#S).choose k := by
  have e := transport X Y l k F (fun _ => powersetCard k S)
    (fun x t => x \ t) (fun x t => x ∪ t) low (by
      intro x hx t ht c
      have s := ht.trans (size _ hx)
      exact ⟨step x hx t ht c,mem_powersetCard.mpr ⟨s.trans (vertices _ hx),c⟩,
        sdiff_union_of_subset s⟩)
  simpa only [card_powersetCard,sum_const,Nat.nsmul_eq_mul] using e

theorem insert_bits (low : ∀ x ∈ X, l ≤ #(F x)) (size : ∀ x ∈ X, F x ⊆ S \ x)
    (step : ∀ x ∈ X, ∀ t ⊆ F x, #t=k → x ∪ t ∈ Y) :
    #X * l.choose k ≤ #Y * (#S).choose k := by
  have e := transport X Y l k F (fun _ => powersetCard k S)
    (fun x t => x ∪ t) (fun x t => x \ t) low (by
      intro x hx t ht c
      have s := ht.trans (size _ hx)
      have d : Disjoint t x := Finset.disjoint_left.mpr
        fun _ hp => (mem_sdiff.mp (s hp)).2
      exact ⟨step x hx t ht c,
        mem_powersetCard.mpr ⟨fun p hp => (mem_sdiff.mp (s hp)).1,c⟩,
        by rw [union_comm,union_sdiff_cancel_left d]⟩)
  simpa only [card_powersetCard,sum_const,Nat.nsmul_eq_mul] using e

theorem reverse (low : ∀ x ∈ X, l ≤ #(x ∩ F x)) (few : ∀ x ∈ X, #(F x \ x) ≤ R)
    (vertices : ∀ x ∈ X, x ⊆ S)
    (step : ∀ x ∈ X, ∀ t ⊆ x ∩ F x, #t=k → F (x \ t) = F x) :
    #X * l.choose k ≤ 2^#S * (R+k).choose k := by
  let Y := S.powerset.filter fun y => #(F y \ y) ≤ R+k
  have e := transport X Y l k (fun x => x ∩ F x) (fun y => powersetCard k (F y \ y))
    (fun x t => x \ t) (fun x t => x ∪ t) low (by
      intro x hx t ht c
      have s : t ⊆ x := fun _ hp => (mem_inter.mp (ht hp)).1
      have a : t ⊆ F x := fun _ hp => (mem_inter.mp (ht hp)).2
      have eq : F (x \ t) \ (x \ t) = (F x \ x) ∪ t := by
        rw [step _ hx _ ht c]
        ext i
        simp only [mem_sdiff,mem_union]
        have n : i ∈ t → i ∈ F x := fun h => a h
        tauto
      refine ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,?_⟩,mem_powersetCard.mpr ⟨?_,c⟩,
        sdiff_union_of_subset s⟩
      · exact fun i hi => vertices x hx (mem_sdiff.mp hi).1
      · rw [eq]
        exact (card_union_le _ _).trans (Nat.add_le_add (few x hx) c.le)
      · rw [eq]; exact subset_union_right)
  have u : #Y ≤ 2^#S := (card_le_card (filter_subset _ _)).trans (card_powerset _).le
  refine e.trans (le_trans (b:=∑ _y ∈ Y, (R+k).choose k) ?_ ?_)
  · apply sum_le_sum
    intro y hy
    rw [card_powersetCard]
    exact Nat.choose_le_choose k (mem_filter.mp hy).2
  · rw [sum_const,Nat.nsmul_eq_mul]; exact Nat.mul_le_mul_right _ u

/-- A small Hamming-weight exceptional set, with an integer Chernoff bound. -/
theorem light (vertices : ∀ x ∈ X, x ⊆ S) (few : ∀ x ∈ X, #x < l) :
    #X * 2^(#S-l) ≤ 3^#S := by
  have d : X ⊆ S.powerset := fun x hx => mem_powerset.mpr (vertices x hx)
  calc
    _ = ∑ _x ∈ X, 2^(#S-l) := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ ∑ x ∈ X, 1^#x * 2^(#S-#x) := by
      apply sum_le_sum
      intro x hx
      rw [one_pow,one_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left (few x hx).le _)
    _ ≤ ∑ x ∈ S.powerset, 1^#x * 2^(#S-#x) := sum_le_sum_of_subset d
    _ = _ := sum_pow_mul_eq_add_pow 1 2 S

#print axioms transport
#print axioms remove
#print axioms insert_bits
#print axioms reverse
#print axioms light

end Count
end ThreeCubesResearch.SCrit
