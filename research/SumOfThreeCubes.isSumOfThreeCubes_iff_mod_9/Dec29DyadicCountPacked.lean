import Dec29DyadicCountProjection

/-! Counting with two plane coordinates, a single residue and a bounded number of time intervals. -/
namespace ThreeCubesResearch.DyadicCount

open Stride
open QuadLift (Box)
open Finset

variable {S : Finset ℕ} {W : ℕ → Vec} {C J N b : ℕ} {u : Fin 3} {A : Vec}

theorem packed (p : 0< b) (a : A u≠0)
    (loc : ∀ i ∈ S, J≤ i ∧ i< J+b^2)
    (size : ∀ i ∈ S, Box ((N:ℤ)*b) (W i)) (plane : ∀ i ∈ S, polar (W i) A=0)
    (res : ∀ i j : ℕ, 2^i%b=2^j%b → ∀ k, W i k ≡ W j k [ZMOD b])
    (gap : ∀ i ∈ S, ∀ j ∈ S, W i=W j → i< j → b^2≤ C*(j-i)) :
    S.card ≤ (C+1)*(b*((2*N+1)*(2*N+1))) := by
  let f (i : ℕ) := (slot C J (b^2) i,2^i%b,bucket b N (W i (u+1)),bucket b N (W i (u+2)))
  let P := range (C+1) ×ˢ range b ×ˢ range (2*N+1) ×ˢ range (2*N+1)
  have t : S.card ≤ P.card := by
    apply card_le_card_of_injOn f
    · intro i h
      exact mem_product.mpr ⟨mem_range.mpr (slot_size (by positivity) (loc i h).2),
        mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ p),mem_product.mpr
          ⟨mem_range.mpr (bucket_size p (size i h _)),mem_range.mpr (bucket_size p (size i h _))⟩⟩⟩
    · intro i hi j hj d
      simp only [f,Prod.mk.injEq] at d
      obtain ⟨w,s,x,y⟩ := d
      have l := projection a (plane i hi) (plane j hj)
        (bucket_inj p (size i hi _) (size j hj _) (res i j s _) x)
        (bucket_inj p (size i hi _) (size j hj _) (res i j s _) y)
      rcases lt_trichotomy i j with v|v|v
      · exact False.elim ((slot_gap (by positivity) (loc i hi).1 v w).not_ge (gap i hi j hj l v))
      · exact v
      · exact False.elim ((slot_gap (by positivity) (loc j hj).1 v w.symm).not_ge (gap j hj i hi l.symm v))
  simpa only [P,card_product,card_range] using t

#print axioms packed

end ThreeCubesResearch.DyadicCount
