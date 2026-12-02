import RescaledSectionTargets
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic

/-! Finiteness on each fixed square multiple of squarefree integers implies
zero natural density. The tail estimate below is a finite telescoping sum. -/
namespace ThreeCubesResearch.SquarefreeSliceDensity
open Finset Set

noncomputable def count (S : Set ℕ) (B : ℕ) : ℕ := by
  classical
  exact ((range (B+1)).filter fun n => n≠0 ∧ n∈S).card

private theorem step (B k : ℕ) (hk : 0<k) :
    B/(k+1)^2+B/(k+1)≤B/k := by
  apply (Nat.le_div_iff_mul_le hk).mpr
  have a : B/(k+1)^2*(k+1)≤B/(k+1) := by
    rw [pow_two,←Nat.div_div_eq_div_mul]
    exact Nat.div_mul_le_self _ _
  have b := Nat.div_mul_le_self B (k+1)
  calc
    _ = B/(k+1)^2*k+B/(k+1)*k := Nat.add_mul _ _ _
    _ ≤ B/(k+1)+B/(k+1)*k := Nat.add_le_add_right
      ((Nat.mul_le_mul_left _ (Nat.le_succ k)).trans a) _
    _ = B/(k+1)*(k+1) := by ring
    _ ≤ B := b

/-- A finite upper bound for the tail of the reciprocal-square sum with natural division. -/
theorem tail (B T j : ℕ) (ht : 0<T) :
    (∑ k ∈ Ico T (T+j), B/(k+1)^2)+B/(T+j)≤B/T := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,Finset.sum_Ico_succ_top (by omega : T≤T+j)]
    have h := step B (T+j) (by omega)
    change (∑ k ∈ Finset.Ico T (T+j), B/(k+1)^2)+B/(T+j+1)^2+B/(T+j+1)≤B/T
    omega

/-- An integer formulation of zero natural density, with a reciprocal
bound for every positive denominator. -/
theorem density_zero (S : Set ℕ)
    (slices : ∀ u : ℕ, 0<u → {m : ℕ | Squarefree m ∧ u^2*m∈S}.Finite) :
    ∀ q : ℕ, 0<q → ∃ N : ℕ, ∀ B≥N, q*count S B≤B := by
  classical
  intro q hq
  let T := 2*q
  have ht : 0<T := by dsimp [T]; omega
  let E := ⋃ u ∈ (Finset.Icc 1 T : Finset ℕ), (fun m : ℕ => u^2*m) '' {m : ℕ | Squarefree m ∧ u^2*m∈S}
  have ef : E.Finite := (Finset.Icc 1 T).finite_toSet.biUnion (fun u hu => (slices u (Finset.mem_Icc.mp hu).1).image _)
  let F := ef.toFinset
  refine ⟨T*(F.card+1),?_⟩
  intro B hB
  have tb : T≤B := by nlinarith
  let mult (k : ℕ) := (range (B+1)).filter fun n => n≠0 ∧ (k+1)^2∣n
  have sub : ((range (B+1)).filter fun n => n≠0 ∧ n∈S) ⊆ F ∪ (Finset.Ico T B).biUnion mult := by
    intro n hn
    obtain ⟨hR,ne,ins⟩ := Finset.mem_filter.mp hn
    obtain ⟨m,u,hm,hu,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero ne)
    have ub : u≤B := by
      have le := Nat.le_of_dvd (Nat.pos_of_ne_zero ne) (show u^2∣n from ⟨m,eq.symm⟩)
      have := Finset.mem_range.mp hR
      nlinarith
    by_cases small : u≤T
    · apply Finset.mem_union_left
      apply ef.mem_toFinset.mpr
      exact Set.mem_iUnion.mpr ⟨u,Set.mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hu,small⟩,
        m,⟨sf,eq ▸ ins⟩,eq⟩⟩
    · apply Finset.mem_union_right
      apply Finset.mem_biUnion.mpr
      have pred : u-1+1=u := by omega
      exact ⟨u-1,Finset.mem_Ico.mpr ⟨by omega,by omega⟩,Finset.mem_filter.mpr ⟨hR,ne,by rw [pred]; exact ⟨m,eq.symm⟩⟩⟩
  have c : count S B≤F.card+∑ k ∈ Finset.Ico T B, B/(k+1)^2 := by
    apply (Finset.card_le_card sub).trans
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    apply Finset.card_biUnion_le.trans
    apply le_of_eq
    exact Finset.sum_congr rfl (fun k _ => Nat.card_multiples' B ((k+1)^2))
  have tt := tail B T (B-T) ht
  rw [Nat.add_sub_of_le tb] at tt
  have cc : count S B≤F.card+B/T := c.trans (Nat.add_le_add_left ((Nat.le_add_right _ _).trans tt) _)
  have mul := Nat.mul_le_mul_left q cc
  have b := Nat.div_mul_le_self B T
  dsimp [T] at b hB mul
  nlinarith

/-- Even allowing arbitrary rational parameter and rational rescaling, the
positive integral targets of a section in this homogeneous model have zero
natural density. -/
theorem section_density_zero (L : ℤ) (hn : L≠0) (Q : ℤ → Polynomial ℤ)
    (deg : ∀ b : ℤ, b≠0 → (Q b).natDegree≠0) (P : ℤ → ℤ → Fin 3 → ℤ)
    (level : ∀ a b, ∑ i, (P a b i)^3=a*b^2*((Q b).eval a)^3)
    (cert : ∀ a b, IsCoprime a b → ∃ W : Fin 3 → ℤ, ∑ i, W i*P a b i=L) :
    let S := {n : ℕ | ∃ (a b : ℤ) (s : ℚ) (v : Fin 3 → ℤ), IsCoprime a b ∧
      (∀ i, (v i:ℚ)=s*(P a b i:ℚ)) ∧ ∑ i, (v i)^3=(n:ℤ)}
    ∀ q : ℕ, 0<q → ∃ N : ℕ, ∀ B≥N, q*count S B≤B := by
  dsimp only
  apply density_zero
  intro u hu
  have fc := RescaledSectionTargets.fixed_squarefree_multiplier L ((u:ℤ)^2) hn
    (by positivity) Q deg P level cert
  apply (fc.preimage (f := (Nat.cast : ℕ → ℤ)) Nat.cast_injective.injOn).subset
  rintro m ⟨sf,a,b,s,v,cp,ev,en⟩
  exact ⟨Int.squarefree_natCast.mpr sf,a,b,s,v,cp,ev,by exact_mod_cast en⟩

#print axioms section_density_zero
#print axioms density_zero
end ThreeCubesResearch.SquarefreeSliceDensity
