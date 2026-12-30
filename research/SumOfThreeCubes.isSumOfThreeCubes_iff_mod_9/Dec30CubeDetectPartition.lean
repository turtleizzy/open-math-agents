import Dec30CubeDetectFilter
import Dec30CubeDetectUpper
import Dec30SieveSequence

/-! The exceptional-divisor estimate on an arbitrary set of primes satisfying the exclusions. -/
namespace ThreeCubesResearch.CubeDetect

open Finset Filter Topology
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section

variable {A B D : ℕ → Prop} {s w u : ℝ}

open Sieve
variable {L p q : ℕ} {m : ℤ} {S : Finset ℕ}

variable {R C B K : ℕ} {E : ℕ → ℕ → Prop} {J : ℝ}

theorem partition (a : Primes S) (r : Rare E J)
    (h : ∀ p, A p → Ready S p) (t : ∀ p, A p → B< p → Covered E C p)
    (k : 0< K) (b : B≤ R) (u : 2≤ R) :
    theta (select A (R^16)) ≤
      (R:ℝ)^2 + ((J/K^2)*(R:ℝ)^16 +
       64*(3*(((C+1)*R^8:ℕ):ℝ)*((K*R^8:ℕ):ℝ)*rho S^2 +
        ((((C+1)*R^8:ℕ):ℝ)+((K*R^8:ℕ):ℝ))*modulus S*R^6)) := by
  classical
  let T := select A (R^16)
  let F := T.filter (fun p => R< p ∧ Early E K R p)
  let G := T.filter (fun p => R< p ∧ ¬Early E K R p)
  have sub : T ⊆ Icc 1 R ∪ (F ∪ G) := by
    intro p i
    by_cases m : p≤ R
    · exact mem_union_left _ (mem_Icc.mpr ⟨(h p (mem_filter.mp i).2).1.one_le,m⟩)
    have v := Nat.lt_of_not_ge m
    by_cases e : Early E K R p
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨i,v,e⟩))
    exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨i,v,e⟩))
  apply (theta_mono sub).trans
  apply (theta_union _ _).trans
  apply add_le_add (small_theta R)
  apply (theta_union _ _).trans
  apply add_le_add
  · apply early_bound r k R
    intro p i
    obtain ⟨m,_,e⟩ := mem_filter.mp i
    exact ⟨(h p (mem_filter.mp m).2).1,e⟩
  apply shifted u a ((C+1)*R^8) (K*R^8)
  · intro p i
    exact (mem_Icc.mp (mem_filter.mp (mem_filter.mp i).1).1).2
  intro p i
  obtain ⟨m,l,e⟩ := mem_filter.mp i
  obtain ⟨s,hp⟩ := mem_filter.mp m
  have wp := h p hp
  exact ⟨wp,l,inside k u wp.1 (mem_Icc.mp s).2 (t p hp (b.trans_lt l)) e⟩

#print axioms partition

end

end ThreeCubesResearch.CubeDetect
