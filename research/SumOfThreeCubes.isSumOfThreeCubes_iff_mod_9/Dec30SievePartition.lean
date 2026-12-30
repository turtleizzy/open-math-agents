import Dec30SieveExceptional

/-! A prime in the selected classes contributes to one of three explicit ranges. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

variable {S T U : Finset ℕ}

variable {L M : ℕ}

variable {C K B : ℕ} {J : ℝ} {E : ℕ → ℕ → Prop}

def Trapped (E : ℕ → ℕ → Prop) (C B L : ℕ) :=
  ∀ p : ℕ, p.Prime → B< p → (p:ZMod L)=1 → Covered E C p

theorem small_theta (R : ℕ) : theta (Icc 1 R) ≤ (R:ℝ)^2 := by
  have i (p : ℕ) (t : p ∈ Icc 1 R) : Real.log p ≤ (R:ℝ) := by
    have a : (0:ℝ)< p := by exact_mod_cast (mem_Icc.mp t).1
    have b : (p:ℝ)≤ R := by exact_mod_cast (mem_Icc.mp t).2
    linarith only [b,Real.log_le_sub_one_of_pos a]
  exact (sum_le_sum i).trans (by simp [sq])

theorem portion {A : Finset (ZMod M)} (a : Primes S) (r : Rare E J)
    (h : family L S A) (t : Trapped E C B L)
    (k : 0< K) (b : B≤ R) (u : 2≤ R) :
    theta (pick A (R^16)) ≤
      (R:ℝ)^2 + ((J/K^2)*(R:ℝ)^16 +
       64*(3*(((C+1)*R^8:ℕ):ℝ)*((K*R^8:ℕ):ℝ)*rho S^2 +
        ((((C+1)*R^8:ℕ):ℝ)+((K*R^8:ℕ):ℝ))*modulus S*R^6)) := by
  classical
  let T := pick A (R^16)
  let F := T.filter (fun p => R< p ∧ Early E K R p)
  let G := T.filter (fun p => R< p ∧ ¬Early E K R p)
  have sub : T ⊆ Icc 1 R ∪ (F ∪ G) := by
    intro p i
    by_cases m : p≤ R
    · exact mem_union_left _ (mem_Icc.mpr ⟨(ready_pick h i).1.1.one_le,m⟩)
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
    exact ⟨(ready_pick h m).1.1,e⟩
  apply shifted u a ((C+1)*R^8) (K*R^8)
  · intro p i
    exact (ready_pick h (mem_filter.mp i).1).2.2
  intro p i
  obtain ⟨m,l,e⟩ := mem_filter.mp i
  obtain ⟨wp,hp,n⟩ := ready_pick h m
  exact ⟨wp,l,inside k u wp.1 n (t p wp.1 (b.trans_lt l) hp) e⟩

#print axioms portion

end

end ThreeCubesResearch.Sieve
