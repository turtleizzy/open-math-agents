import Dec28XSGroups

/-! Weighted vector labels after gathering. -/
namespace ThreeCubesResearch.XS.Sparse

open Finset Filter
open scoped Classical

variable {S : Set ℕ} {R B i j M K t : ℕ} {ρ p : ℕ → ℕ} {w : ℕ → Label}

noncomputable def weighted (S : Set ℕ) (ρ : ℕ → ℕ) (R : ℕ)
    (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j∈children S ρ R i, v j * 2^(j-i)

noncomputable def merged (S : Set ℕ) (ρ : ℕ → ℕ) (R : ℕ)
    (w : ℕ → Label) (i : ℕ) : Label :=
  (weighted S ρ R (fun j => (w j).1) i,
   weighted S ρ R (fun j => (w j).2.1) i,
   weighted S ρ R (fun j => (w j).2.2) i)

theorem merged_single (e : children S ρ R i={i}) (w : ℕ → Label) :
    merged S ρ R w i=w i := by simp [merged,weighted,e]

theorem Moves.preserve (m : Moves S ρ R) {a : Label} (h : Rich S w a) :
    Rich (ρ '' S) (merged S ρ R w) a := by
  intro L
  obtain ⟨i,hi,e,l⟩ := h (max L R)
  obtain ⟨t,b⟩ := m.alone l (le_max_right _ _)
  exact ⟨i,by omega,(merged_single b w).trans e,t,fun j hj ne =>
    (l.shrink (le_max_left _ _)).2 j (m.subset hj) ne⟩

theorem weighted_bound {v : ℕ → ℤ} {D : ℤ}
    (d : 0≤D) (h : ∀ i∈S, |v i| ≤ D) (ρ : ℕ → ℕ) (R i : ℕ) :
    |weighted S ρ R v i| ≤ ((R:ℤ)+1)*(D*2^R) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have count : (children S ρ R i).card ≤ R+1 := by
    have sub : children S ρ R i ⊆ Icc i (i+R) :=
      (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card sub).trans (by rw [Nat.card_Icc]; omega)
  have one (j : ℕ) (hj : j∈children S ρ R i) : |v j*2^(j-i)| ≤ D*2^R := by
    obtain ⟨_,u,s⟩ := in_box.mp (mem_filter.mp hj).1
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤2^(j-i))]
    exact mul_le_mul (h j s) (pow_le_pow_right₀ (by decide) (by omega)) (by positivity) d
  refine (sum_le_card_nsmul _ _ _ one).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)

theorem Palette.merged (pa : Palette S w) (ρ : ℕ → ℕ) (R : ℕ) :
    Palette (ρ '' S) (Sparse.merged S ρ R w) := by
  obtain ⟨A,hA⟩ := pa
  let f := fun a : Label => |a.1| + |a.2.1| + |a.2.2|
  let D := ∑ a∈A, f a
  have p (a : Label) (_ : a∈A) : 0≤f a := by dsimp [f]; positivity
  have d : 0≤D := sum_nonneg p
  have bd (i : ℕ) (hi : i∈S) :
      |(w i).1| ≤ D ∧ |(w i).2.1| ≤ D ∧ |(w i).2.2| ≤ D := by
    have ub : f (w i)≤D := single_le_sum p (hA i hi)
    dsimp only [f] at ub
    have a := abs_nonneg (w i).1
    have b := abs_nonneg (w i).2.1
    have c := abs_nonneg (w i).2.2
    omega
  let E := ((R:ℤ)+1)*(D*2^R)
  let I := Icc (-E) E
  refine ⟨I ×ˢ I ×ˢ I,?_⟩
  intro i _
  exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (weighted_bound d
      (fun j hj => (bd j hj).1) ρ R i)),mem_product.mpr ⟨
    mem_Icc.mpr (abs_le.mp (weighted_bound d (fun j hj => (bd j hj).2.1) ρ R i)),
    mem_Icc.mpr (abs_le.mp (weighted_bound d (fun j hj => (bd j hj).2.2) ρ R i))⟩⟩

def Stage (S : Set ℕ) (w : ℕ → Label) (p : ℕ → ℕ) (t : ℕ) : Prop :=
  ∀ᶠ i : ℕ in atTop, i∈S → Rich S w (w i) ∨ t≤p i

theorem Stage.next (h : Stage S w p t) (q : Quota S p K)
    (m : Moves S (gather S w B) R)
    (hb : ∀ i>B, Lonely S B i → Rich S w (w i)) :
    Stage (gather S w B '' S) (merged S (gather S w B) R w)
      (total S (gather S w B) R p) (t+1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  apply eventually_atTop.mpr
  refine ⟨max N (B+1),?_⟩
  intro i hi si
  rcases gather_groups m hb si (by omega) with ⟨e,r⟩|⟨j,hj,bad,k,hk,ne⟩
  · left
    rw [merged_single e]
    exact m.preserve r
  right
  obtain ⟨sj,fj⟩ := m.mem.mp hj
  have lj := m.le j sj
  have low := (hN j (by omega) sj).resolve_left bad
  have pos := q.1 k (m.mem.mp hk).1
  let A := children S (gather S w B) R i
  have sub : ({k,j}:Finset ℕ) ⊆ A := by simp [Finset.subset_iff,A,hk,hj]
  have le := sum_le_sum_of_subset (f:=p) sub
  rw [sum_pair ne] at le
  exact (show t+1≤p k+p j by omega).trans le

#print axioms Stage.next
#print axioms Palette.merged
end ThreeCubesResearch.XS.Sparse
